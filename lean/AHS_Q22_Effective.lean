module

public import AHS_Q22_All

@[expose] public section


/-!
# AHS Question 22 in all dimensions. Executable decision with witnesses

The main interface is `AHSQ22.Effective.run`. It checks the lattice-convexity
promise and returns either the full observer set or an infinite arithmetic
ray. See `run_spec` and `ahs_q22_all_dims`. The ray decision procedure
`rayDecision` is executable on its own. The last section also verifies
the lattice width of the 15-point example.
-/

/-! ## 1. Deciding Boolean combinations of integral linear tests -/

/-!
A decision procedure for universal Boolean combinations of integral affine signs.
Read all coordinates simultaneously, least significant signed digit first. A state
is the vector of carries. Each reachable state is realized by an integer point;
bounded carries make the saturation a terminating computation.
-/
namespace AHSQ22.Effective
namespace Digits
variable {ι α : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def digits (α : Type) [Fintype α] [DecidableEq α] : Finset (α → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-1) 1

def step (A : ι → α → ℤ) (b : ι → ℤ) (z : α → ℤ) : ι → ℤ :=
  fun i => (b i + ∑ j, A i j * z j) / 2

def marks (A : ι → α → ℤ) (b : ι → ℤ) (x : α → ℤ) : ι → Bool :=
  fun i => decide (0 ≤ b i + ∑ j, A i j * x j)

variable (A : ι → α → ℤ)

omit [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem shift (b : ι → ℤ) (z x : α → ℤ) :
    marks A (step A b z) x = marks A b (fun j => z j + 2 * x j) := by
  funext i
  have h : ∑ j, A i j * (z j + 2 * x j) =
      ∑ j, A i j * z j + 2 * ∑ j, A i j * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [marks, step, h]
  congr 1
  apply propext
  omega

def grow (S : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  S ∪ S.biUnion fun c => (digits α).image (step A c)

def layers (b : ι → ℤ) : ℕ → Finset (ι → ℤ)
  | 0 => {b}
  | n + 1 => grow A (layers b n)

omit [DecidableEq ι] in
theorem mem_grow (S : Finset (ι → ℤ)) (c : ι → ℤ) :
    c ∈ grow A S ↔ c ∈ S ∨ ∃ a ∈ S, ∃ z ∈ digits α, step A a z = c := by
  simp [grow]

theorem stable (b : ι → ℤ) : ∃ n, layers A b (n+1) = layers A b n := by
  let B : ι → ℤ := fun i => |b i| + ∑ j, |A i j|
  let box := Fintype.piFinset fun i => Finset.Icc (-B i) (B i)
  have hb : ∀ n, layers A b n ⊆ box := by
    intro n
    induction n with
    | zero =>
      intro c hc
      simp only [layers, Finset.mem_singleton] at hc
      subst c
      apply Fintype.mem_piFinset.mpr
      intro i
      have hp : |b i| ≤ B i := le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => abs_nonneg (A i j))
      exact Finset.mem_Icc.mpr (abs_le.mp hp)
    | succ n ih =>
      intro c hc
      rw [layers, mem_grow] at hc
      rcases hc with hc | ⟨a,ha,z,hz,rfl⟩
      · exact ih hc
      apply Fintype.mem_piFinset.mpr
      intro i
      have hab := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (ih ha) i)
      have hs : |∑ j, A i j * z j| ≤ B i := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_trans ?_ (le_add_of_nonneg_left (abs_nonneg (b i))))
        apply Finset.sum_le_sum
        intro j _
        have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz j)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr h)
      have := abs_le.mp hs
      rw [Finset.mem_Icc, step]
      omega
  by_contra! h
  have hn : ∀ n, n ≤ (layers A b n).card := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have sub : layers A b n ⊂ layers A b (n+1) := by
        apply Finset.ssubset_iff_of_subset (show layers A b n ⊆ layers A b (n+1) from
          fun _ hq => (mem_grow A _ _).mpr (Or.inl hq)) |>.mpr
        by_contra! no
        exact h n (Finset.Subset.antisymm (fun _ hc => no _ hc)
          (fun _ hq => (mem_grow A _ _).mpr (Or.inl hq)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card sub))
  have := (hn (box.card+1)).trans (Finset.card_le_card (hb _))
  omega

def closure (b : ι → ℤ) := layers A b (Nat.find (stable A b))

theorem closed (b : ι → ℤ) : grow A (closure A b) = closure A b :=
  Nat.find_spec (stable A b)

theorem start (b : ι → ℤ) : b ∈ closure A b := by
  suffices h : ∀ n, b ∈ layers A b n from h _
  intro n
  induction n with
  | zero => simp [layers]
  | succ _ ih => exact (mem_grow A _ _).mpr (Or.inl ih)

omit [DecidableEq ι] in
theorem realizable (b : ι → ℤ) (n : ℕ) (c : ι → ℤ) (hc : c ∈ layers A b n) (x : α → ℤ) :
    ∃ y, marks A c x = marks A b y := by
  induction n generalizing c x with
  | zero =>
    simp only [layers, Finset.mem_singleton] at hc
    exact ⟨x, by rw [hc]⟩
  | succ n ih =>
    rw [layers, mem_grow] at hc
    rcases hc with h | ⟨a,ha,z,_,rfl⟩
    · exact ih _ h x
    rw [shift]
    exact ih _ ha _

def test (b : ι → ℤ) (f : (ι → Bool) → Bool) : Bool :=
  decide (∀ c ∈ closure A b, f (marks A c 0) = true)

theorem test_iff (b : ι → ℤ) (f : (ι → Bool) → Bool) :
    test A b f = true ↔ ∀ x, f (marks A b x) = true := by
  rw [test, decide_eq_true_eq]
  constructor
  · intro ok
    have base : ∀ (n : ℕ) c, c ∈ closure A b → ∀ x : α → ℤ,
        (∀ j, -(n : ℤ) ≤ x j ∧ x j ≤ n) → f (marks A c x) = true := by
      intro n
      induction n with
      | zero =>
        intro c hc x hx
        have he : x = 0 := funext fun j => by
          have := hx j
          change x j = 0
          omega
        rw [he]
        exact ok c hc
      | succ n ih =>
        intro c hc x hx
        let y : α → ℤ := fun j => if x j < 0 then -((-x j) / 2) else x j / 2
        let z := fun j => x j - 2 * y j
        have hz : z ∈ digits α := by
          apply Fintype.mem_piFinset.mpr
          intro j
          rw [Finset.mem_Icc]
          dsimp [z,y]
          split <;> omega
        have hc' : step A c z ∈ closure A b := by
          rw [← closed A b]
          exact (mem_grow A _ _).mpr (.inr ⟨c,hc,z,hz,rfl⟩)
        have hy : ∀ j, -(n : ℤ) ≤ y j ∧ y j ≤ n := by
          intro j
          have := hx j
          dsimp [y]
          split <;> omega
        have hh := ih _ hc' y hy
        rw [shift, show (fun j => z j + 2 * y j) = x by funext j; dsimp [z]; ring] at hh
        exact hh
    intro x
    apply base (∑ j, (x j).natAbs) _ (start A b)
    intro j
    have := Finset.single_le_sum (f := fun i => (x i).natAbs)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro h c hc
    obtain ⟨y, he⟩ := realizable A b _ c hc 0
    rw [he]
    exact h y

end Digits
end AHSQ22.Effective

/-! ## 2. Real elimination with strict and weak inequalities -/

/-!
Integral Fourier-Motzkin projection, including strict inequalities. All
computations are over integers. The witness variables range over the reals.
-/
namespace AHSQ22.Effective
open Finset
abbrev Form (α : Type) := (α → ℤ) × ℤ
abbrev Row (α β : Type) := Bool × (β → ℤ) × Form α

def sign (strict : Bool) (x : ℝ) : Prop := 0 ≤ x ∧ (strict = true → 0 < x)

lemma sign_pos {x : ℝ} (s : Bool) (h : 0 < x) : sign s x := ⟨h.le, fun _ => h⟩

lemma sign_scale {x a : ℝ} {s : Bool} (ha : 0 < a) :
    sign s (a * x) ↔ sign s x := by
  unfold sign
  rw [mul_nonneg_iff_of_pos_left ha, mul_pos_iff_of_pos_left ha]

lemma sign_mono {x y : ℝ} {s : Bool} (h : sign s x) (e : x ≤ y) : sign s y :=
  ⟨h.1.trans e, fun hs => (h.2 hs).trans_le e⟩

lemma sign_add {s t : Bool} {x y : ℝ} (h : sign s x) (g : sign t y) :
    sign (s || t) (x+y) := by
  refine ⟨add_nonneg h.1 g.1, fun q => ?_⟩
  rcases Bool.or_eq_true_iff.mp q with a|a
  · exact add_pos_of_pos_of_nonneg (h.2 a) g.1
  · exact add_pos_of_nonneg_of_pos h.1 (g.2 a)

lemma between {γ : Type} (L U : Finset γ) (f : γ → ℝ) (s : γ → Bool)
    (h : ∀ i ∈ L, ∀ j ∈ U, sign (s i || s j) (f j - f i)) :
    ∃ t : ℝ, (∀ i ∈ L, sign (s i) (t - f i)) ∧
      (∀ j ∈ U, sign (s j) (f j - t)) := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · subst L
    rcases U.eq_empty_or_nonempty with hU | hU
    · exact ⟨0, by simp, by simp [hU]⟩
    obtain ⟨j,_,hj⟩ := U.exists_min_image f hU
    exact ⟨f j - 1, by simp, fun k hk => sign_pos _ (by linarith [hj k hk])⟩
  obtain ⟨i,hi,him⟩ := L.exists_max_image f hL
  rcases U.eq_empty_or_nonempty with hU | hU
  · exact ⟨f i + 1, fun k hk => sign_pos _ (by linarith [him k hk]), by simp [hU]⟩
  obtain ⟨j,hj,hjm⟩ := U.exists_min_image f hU
  rcases (sub_nonneg.mp (h i hi j hj).1).lt_or_eq with lt | eq
  · exact ⟨(f i + f j) / 2, fun k hk => sign_pos _ (by linarith [him k hk]),
      fun k hk => sign_pos _ (by linarith [hjm k hk])⟩
  refine ⟨f i, fun k hk => ?_, fun k hk => ?_⟩
  · rw [eq]
    exact ⟨(h k hk j hj).1, fun g => (h k hk j hj).2 (by simp [g])⟩
  · exact ⟨(h i hi k hk).1, fun g => (h i hi k hk).2 (by simp [g])⟩

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

def valZ (r : Form α) (y : α → ℤ) : ℤ := r.2 + ∑ j, r.1 j * y j

def val (r : Row α β) (y : α → ℤ) (w : β → ℝ) : ℝ :=
  (valZ r.2.2 y : ℝ) + ∑ j, (r.2.1 j : ℝ) * w j

def sat (S : Finset (Row α β)) (y : α → ℤ) (w : β → ℝ) : Prop :=
  ∀ r ∈ S, sign r.1 (val r y w)

def mix (i : β) (l u : Row α β) : Row α β :=
  let a := l.2.1 i
  let b := -u.2.1 i
  (l.1 || u.1, fun j => a * u.2.1 j + b * l.2.1 j,
    fun j => a * u.2.2.1 j + b * l.2.2.1 j, a * u.2.2.2 + b * l.2.2.2)

def lower (S : Finset (Row α β)) (i : β) := S.filter (fun r => 0 < r.2.1 i)
def upper (S : Finset (Row α β)) (i : β) := S.filter (fun r => r.2.1 i < 0)

def cut (S : Finset (Row α β)) (i : β) : Finset (Row α β) :=
  S.filter (fun r => r.2.1 i = 0) ∪
    (lower S i).biUnion (fun l => (upper S i).image (mix i l))

omit [DecidableEq β] in
lemma val_mix (i : β) (l u : Row α β) (y : α → ℤ) (w : β → ℝ) :
    val (mix i l u) y w =
    (l.2.1 i : ℝ) * val u y w + (-(u.2.1 i : ℝ)) * val l y w := by
  simp only [val, valZ, mix, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_sum,
    add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

lemma val_update (i : β) (r : Row α β) (y : α → ℤ) (w : β → ℝ) (t : ℝ) :
    val r y (Function.update w i (w i + t)) =
    val r y w + (r.2.1 i : ℝ) * t := by
  unfold val
  have h : ∀ j, (r.2.1 j : ℝ) * Function.update w i (w i + t) j =
      (r.2.1 j : ℝ) * w j + if i = j then (r.2.1 i : ℝ) * t else 0 := by
    intro j
    by_cases e : i = j
    · subst j; simp [mul_add]
    · simp [e, Ne.symm e]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, add_assoc]

lemma sat_cut (S : Finset (Row α β)) (i : β) (y : α → ℤ) (w : β → ℝ) :
    sat (cut S i) y w ↔ ∃ t : ℝ, sat S y (Function.update w i (w i + t)) := by
  constructor
  · intro hh
    let f : Row α β → ℝ := fun r => -val r y w / (r.2.1 i : ℝ)
    have hpair : ∀ l ∈ lower S i, ∀ u ∈ upper S i,
        sign (l.1 || u.1) (f u - f l) := by
      intro l hl u hu
      have hp : 0 < (l.2.1 i : ℝ) := by exact_mod_cast (mem_filter.mp hl).2
      have hn : (u.2.1 i : ℝ) < 0 := by exact_mod_cast (mem_filter.mp hu).2
      have h := hh (mix i l u)
        (mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ hu⟩))
      rw [val_mix] at h
      rw [← sign_scale (mul_pos hp (neg_pos.mpr hn))]
      have he : (l.2.1 i : ℝ) * -(u.2.1 i : ℝ) * (f u - f l) =
          (l.2.1 i : ℝ) * val u y w + (-(u.2.1 i : ℝ)) * val l y w := by
        dsimp [f]
        have hl0 := hp.ne'
        have hu0 := hn.ne
        field_simp
        ring
      rw [he]
      exact h
    obtain ⟨t, hL,hU⟩ := between _ _ f Prod.fst hpair
    refine ⟨t, fun r hr => ?_⟩
    rw [val_update]
    rcases lt_trichotomy (r.2.1 i) 0 with h|h|h
    · have hn : (r.2.1 i : ℝ) < 0 := by exact_mod_cast h
      have e := (sign_scale (s:=r.1) (neg_pos.mpr hn)).mpr (hU r (mem_filter.mpr ⟨hr,h⟩))
      convert e using 1
      dsimp [f]
      have := hn.ne
      field_simp
      ring
    · simp only [h, Int.cast_zero, zero_mul, add_zero]
      exact hh r (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
    · have hp : 0 < (r.2.1 i : ℝ) := by exact_mod_cast h
      have e := (sign_scale (s:=r.1) hp).mpr (hL r (mem_filter.mpr ⟨hr,h⟩))
      convert e using 1
      dsimp [f]
      have := hp.ne'
      field_simp
      ring
  · rintro ⟨t,ht⟩ r hr
    have h : ∀ a ∈ S, sign a.1 (val a y w + (a.2.1 i : ℝ) * t) := by
      intro a ha
      rw [← val_update]
      exact ht a ha
    rcases mem_union.mp hr with hz|hp
    · obtain ⟨hr0,he⟩ := mem_filter.mp hz
      simpa only [he,Int.cast_zero,zero_mul,add_zero] using h r hr0
    obtain ⟨l,hl,hu'⟩ := mem_biUnion.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hu'
    have hl' : 0 < (l.2.1 i : ℝ) := by exact_mod_cast (mem_filter.mp hl).2
    have hu' : (u.2.1 i : ℝ) < 0 := by exact_mod_cast (mem_filter.mp hu).2
    rw [val_mix]
    change sign (l.1 || u.1) _
    convert sign_add ((sign_scale (neg_pos.mpr hu')).mpr (h l (mem_filter.mp hl).1))
      ((sign_scale hl').mpr (h u (mem_filter.mp hu).1)) using 1
    ring

def proj (S : Finset (Row α β)) : List β → Finset (Row α β)
  | [] => S
  | i :: is => proj (cut S i) is

lemma sat_proj (S : Finset (Row α β)) (is : List β) (y : α → ℤ) :
    sat (proj S is) y 0 ↔ ∃ w, (∀ j ∉ is, w j = (0:ℝ)) ∧ sat S y w := by
  induction is generalizing S with
  | nil =>
    simp only [proj, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h => ⟨0, fun _ => rfl,h⟩, by
      rintro ⟨w,hw,h⟩
      rwa [show w = 0 by exact funext hw] at h⟩
  | cons i is ih =>
    rw [proj, ih]
    constructor
    · rintro ⟨w, hw,h⟩
      obtain ⟨t,h'⟩ := (sat_cut S i y w).mp h
      refine ⟨_, ?_,h'⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [Function.update_of_ne hj.1, hw j hj.2]
    · rintro ⟨w,hw,h⟩
      refine ⟨Function.update w i 0, fun j hj => ?_, (sat_cut S i y _).mpr ⟨w i, ?_⟩⟩
      · by_cases he : j = i
        · subst j; simp
        rw [Function.update_of_ne he]
        exact hw j (by simp [he,hj])
      · simpa only [Function.update_self, zero_add, Function.update_idem,
          Function.update_eq_self] using h

def finish (r : Row α β) : Form α :=
  (r.2.2.1, r.2.2.2 - if r.1 then 1 else 0)

def order (γ : Type) [Fintype γ] [Encodable γ] : List γ := by
  letI : LinearOrder γ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (univ : Finset γ).sort (· ≤ ·)

lemma mem_order {γ : Type} [Fintype γ] [Encodable γ] (i : γ) : i ∈ order γ := by
  let _ : LinearOrder γ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact Finset.mem_sort (· ≤ ·) |>.mpr (mem_univ i)

variable [Encodable β]

def eliminate (S : Finset (Row α β)) : Finset (Form α) :=
  (proj S (order β)).image finish

theorem eliminate_iff (S : Finset (Row α β)) (y : α → ℤ) :
    (∀ r ∈ eliminate S, 0 ≤ valZ r y) ↔ ∃ w, sat S y w := by
  have e (r : Row α β) : (0 ≤ valZ (finish r) y) ↔ sign r.1 (val r y 0) := by
    simp only [val, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, sign, finish]
    rw [show ((0 : ℝ) ≤ (valZ r.2.2 y : ℝ)) ↔ 0 ≤ valZ r.2.2 y by exact_mod_cast Iff.rfl,
      Int.cast_pos]
    unfold valZ
    cases h : r.1 <;> simp
    omega
  simp only [eliminate, forall_mem_image, e]
  rw [← show sat (proj S (order β)) y 0 ↔
      ∀ r ∈ proj S (order β), sign r.1 (val r y 0) from Iff.rfl, sat_proj]
  simp [mem_order]

end AHSQ22.Effective

/-! ## 3. Testing families of projected polyhedra -/

/-! Decide arbitrary Boolean combinations of projected systems, universally over ℤ. -/
namespace AHSQ22.Effective
open Finset
variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def support (S : ι → Finset (Form α)) : Finset (Form α) := univ.biUnion S

def read (S : ι → Finset (Form α)) (b : ↥(support S) → Bool) (i : ι) : Bool :=
  decide (∀ r ∈ S i, (if h : r ∈ support S then b ⟨r,h⟩ else false) = true)

def judge (S : ι → Finset (Form α)) (f : (ι → Bool) → Bool) : Bool :=
  Digits.test (ι:=↥(support S)) (fun r => r.1.1) (fun r => r.1.2) (fun b => f (read S b))

theorem judge_iff (S : ι → Finset (Form α)) (f : (ι → Bool) → Bool) :
    judge S f = true ↔ ∀ y : α → ℤ, f (fun i => decide (∀ r ∈ S i, 0 ≤ valZ r y)) = true := by
  unfold judge
  rw [Digits.test_iff]
  apply forall_congr'
  intro y
  have eq : read S (Digits.marks (fun r : ↥(support S) => r.1.1) (fun r => r.1.2) y) =
      fun i => decide (∀ r ∈ S i, 0 ≤ valZ r y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [read, decide_eq_true_eq]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro h
    have hr : r ∈ support S := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    simp only [hr,dite_eq_left,Digits.marks,valZ,decide_eq_true_eq]
  rw [eq]

variable [Fintype β] [DecidableEq β] [Encodable β]

def empty (S : Finset (Row α β)) : Bool :=
  judge (fun _ : Unit => eliminate S) (fun b => !b ())

theorem empty_iff (S : Finset (Row α β)) :
    empty S = true ↔ ∀ y, ¬ ∃ w, sat S y w := by
  simp only [empty, judge_iff, Bool.not_eq_true', decide_eq_false_iff_not, eliminate_iff]

end AHSQ22.Effective

/-! ## 4. Affine equations and inequalities -/

namespace AHSQ22.Effective

open Finset
variable {α β : Type} [Fintype α] [Fintype β]

def coord [DecidableEq α] (i : α) : α → ℤ := fun j => if i = j then 1 else 0

def eqn (a : β → ℤ) (b : α → ℤ) (c : ℤ) : Finset (Row α β) :=
  {(false, a, b, c), (false, -a, -b, -c)}

theorem eqn_iff (a : β → ℤ) (b : α → ℤ) (c : ℤ) (y : α → ℤ) (w : β → ℝ) :
    sat (eqn a b c) y w ↔ (c : ℝ) + (∑ j, (b j : ℝ) * (y j : ℝ)) +
      ∑ j, (a j : ℝ) * w j = 0 := by
  simp only [sat,eqn,forall_mem_insert,mem_singleton,forall_eq,sign,Bool.false_eq_true,
    IsEmpty.forall_iff, and_true, val, valZ, Pi.neg_apply, Int.cast_add, Int.cast_neg,
    Int.cast_sum, Int.cast_mul, neg_mul,sum_neg_distrib]
  constructor
  · rintro ⟨h,g⟩
    linarith
  · intro h
    constructor <;> linarith

lemma sat_union (S T : Finset (Row α β)) (y : α → ℤ) (w : β → ℝ) :
    sat (S ∪ T) y w ↔ sat S y w ∧ sat T y w := by
  simp only [sat,forall_mem_union]

lemma sat_many {γ : Type} [Fintype γ] (S : γ → Finset (Row α β))
    (y : α → ℤ) (w : β → ℝ) :
    sat (univ.biUnion S) y w ↔ ∀ i, sat (S i) y w := by
  constructor
  · exact fun h i r hr => h r (mem_biUnion.mpr ⟨i,mem_univ _,hr⟩)
  · intro h r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact h i r hi

lemma sat_one (r : Row α β) (y : α → ℤ) (w : β → ℝ) :
    sat {r} y w ↔ sign r.1 (val r y w) := by simp [sat]

variable [DecidableEq α] [DecidableEq β]

def positive (α : Type) (j : β) : Finset (Row α β) := {(false,coord j,0,0)}

omit [DecidableEq α] in
lemma sat_positive (j : β) (y : α → ℤ) (w : β → ℝ) :
    sat (positive α j) y w ↔ 0 ≤ w j := by
  rw [positive,sat_one]
  simp [sign,val,valZ,coord,ite_mul]

def point (x : α → ℤ) : Finset (Form α) :=
  eliminate (univ.biUnion fun i => eqn (0 : Empty → ℤ) (coord i) (-x i))

lemma point_iff (x y : α → ℤ) : (∀ r ∈ point x, 0 ≤ valZ r y) ↔ y = x := by
  rw [point, eliminate_iff]
  simp only [sat_many,eqn_iff,coord,Int.cast_neg,Int.cast_ite,Int.cast_one,
    Int.cast_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Finset.univ_eq_empty,sum_empty,add_zero,neg_add_eq_zero,Int.cast_inj]
  constructor
  · rintro ⟨_,h⟩
    exact funext fun j => (h j).symm
  · rintro rfl
    exact ⟨0,fun _ => rfl⟩

variable {d : ℕ}

/-- A single common affine system for convex hulls and observer cones. -/
def combo {γ : Type} [Fintype γ] [DecidableEq γ]
    (G : γ → IntPt d) (p : IntPt d) (unitMass : Bool) : Finset (Row (Fin d) γ) :=
  (univ.biUnion (positive (Fin d))) ∪
  (univ.biUnion fun i => eqn (fun x => -G x i) (coord i) (-p i)) ∪
  (if unitMass then eqn 1 0 (-1) else ∅)

theorem combo_iff {γ : Type} [Fintype γ] [DecidableEq γ] (G : γ → IntPt d) (p : IntPt d)
    (u : Bool) (y : IntPt d) (w : γ → ℝ) :
    sat (combo G p u) y w ↔ (∀ j, 0 ≤ w j) ∧
      (∀ i, (y i : ℝ) - p i = ∑ j, w j * (G j i : ℝ)) ∧
      (u = true → ∑ j, w j = 1) := by
  simp only [combo, sat_union, sat_many, sat_positive, eqn_iff]
  rw [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr
  · apply forall_congr'
    intro i
    simp [coord,ite_mul,neg_mul,sum_neg_distrib, mul_comm (w _)]
    constructor <;> intro h <;> linarith
  · cases u
    · simp [sat]
    · simp [eqn_iff]
      constructor <;> intro h <;> linarith

end AHSQ22.Effective

/-! ## 5. Lattice convexity, observer membership and finite coverage -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

lemma weight_ext (X : Finset (IntPt d)) (w : ↥X → ℝ) :
    ∃ u : IntPt d → ℝ, ∀ j : ↥X, u j = w j := by
  exact ⟨fun x => if h : x ∈ X then w ⟨x,h⟩ else 0, fun j => by simp [j.property]⟩

def cone (X : Finset (IntPt d)) (q : IntPt d) :=
  eliminate (combo (fun x : ↥X => q - x.val) q false)

theorem cone_iff (X : Finset (IntPt d)) (q y : IntPt d) :
    (∀ r ∈ cone X q, 0 ≤ valZ r y) ↔ InObsCone X q y := by
  rw [cone, eliminate_iff]
  simp only [combo_iff, Bool.false_eq_true, IsEmpty.forall_iff, and_true,Pi.sub_apply,Int.cast_sub]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨u,hu⟩ := weight_ext X w
    refine ⟨u, fun x hx => ?_, fun i => ?_⟩
    · exact (hu ⟨x,hx⟩).symm ▸ hw ⟨x,hx⟩
    · rw [← sum_coe_sort X, h]
      exact sum_congr rfl fun x _ => by rw [hu]
  · rintro ⟨u,hu,h⟩
    refine ⟨fun x => u x, fun x => hu x x.property, fun i => ?_⟩
    rw [h, ← sum_coe_sort X]

def hull (X : Finset (IntPt d)) :=
  eliminate (combo (fun x : ↥X => x.val) 0 true)

theorem hull_iff (X : Finset (IntPt d)) (y : IntPt d) :
    (∀ r ∈ hull X, 0 ≤ valZ r y) ↔ InConvHull (X.image coePt) (coePt y) := by
  rw [hull,eliminate_iff]
  simp only [combo_iff,Pi.zero_apply, Int.cast_zero, sub_zero, forall_const]
  constructor
  · rintro ⟨w,hw,h,hs⟩
    obtain ⟨u,hu⟩ := weight_ext X w
    rw [inConvHull_iff_mem_convexHull]
    apply mem_hull_of_weights X u
    · intro x hx
      rw [show u x = w ⟨x,hx⟩ from hu ⟨x,hx⟩]
      exact hw _
    · rw [← sum_coe_sort X]
      exact (sum_congr rfl (fun x _ => hu x)).trans hs
    · intro i
      rw [← sum_coe_sort X]
      change _ = (y i : ℝ)
      rw [h i]
      exact sum_congr rfl fun x _ => by rw [hu]
  · rintro ⟨w,hw,hs,h⟩
    refine ⟨fun x => w (coePt x), fun x => hw _ (mem_image_of_mem _ x.property), ?_, ?_⟩
    · intro i
      have e := h i
      rw [sum_image (fun a _ b _ eq => coePt_injective eq), ← sum_coe_sort X] at e
      exact e.symm
    · rw [sum_image (fun a _ b _ eq => coePt_injective eq), ← sum_coe_sort X] at hs
      exact hs

def convexCheck (X : Finset (IntPt d)) : Bool :=
  judge (fun i : Option ↥X => i.elim (hull X) (fun x => point x.val))
    (fun b => !b none || decide (∃ x : ↥X, b (some x) = true))

theorem convexCheck_iff (X : Finset (IntPt d)) :
    convexCheck X = true ↔ IsLatticeConvex X := by
  rw [convexCheck,judge_iff]
  apply forall_congr'
  intro y
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  simp only [Option.elim, hull_iff, point_iff, Subtype.exists]
  simp [imp_iff_not_or]

def obsCheck (X : Finset (IntPt d)) (p : IntPt d) : Bool :=
  decide (p ∉ X) && convexCheck (insert p X)

theorem obsCheck_iff (X : Finset (IntPt d)) (p : IntPt d) :
    obsCheck X p = true ↔ IsObserver X p := by
  rw [obsCheck,Bool.and_eq_true,decide_eq_true_eq,convexCheck_iff]
  rfl

def covers (X O : Finset (IntPt d)) : Bool :=
  judge (Sum.elim (fun x : ↥X => point x.val) (fun q : ↥O => cone X q.val))
    (fun b => decide (∃ i, b i = true))

theorem covers_iff (X O : Finset (IntPt d)) :
    covers X O = true ↔ ∀ y, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  rw [covers,judge_iff]
  apply forall_congr'
  intro y
  simp only [decide_eq_true_eq,Sum.exists,Sum.elim_inl,Sum.elim_inr,point_iff,cone_iff,
    Subtype.exists]
  simp

def listCheck (X O : Finset (IntPt d)) : Bool :=
  decide (∀ q ∈ O, obsCheck X q = true) && covers X O

theorem listCheck_iff (X O : Finset (IntPt d)) :
    listCheck X O = true ↔ (∀ q ∈ O, IsObserver X q) ∧
      ∀ y, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  simp only [listCheck,Bool.and_eq_true,decide_eq_true_eq,obsCheck_iff,covers_iff]

end AHSQ22.Effective

/-! ## 6. A common denominator on projected integral points -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

/-- Mixed weights representing a lattice point modulo the line in direction v.
The line displacement t is arbitrary, and may be negative. -/
def Feas (X : Finset (IntPt d)) (p v z : IntPt d) (a t : ℝ) (w : IntPt d → ℝ) : Prop :=
  0 ≤ a ∧ (∀ x ∈ X, 0 ≤ w x) ∧ a + ∑ x ∈ X, w x = 1 ∧
    ∀ i, a * p i + ∑ x ∈ X, w x * x i + t * v i = (z i : ℝ)

def Grid (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Prop :=
  ∀ z a t w, Feas X p v z a t w → ∃ j : ℤ, (D : ℝ) * a = j

abbrev Vars (X : Finset (IntPt d)) := Option (Option ↥X)
abbrev Ix (d : ℕ) := Option (Fin d)

/-- A violation of the grid has an extra integer coordinate j, with
j < D a < j+1. Real variables are the displacement, apex weight, and X weights. -/
def violations (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    Finset (Row (Ix d) (Vars X)) :=
  (univ.biUnion fun j : Option ↥X => positive (Ix d) (some j)) ∪
  eqn (fun i => i.elim 0 (fun _ => 1)) 0 (-1) ∪
  (univ.biUnion fun i => eqn (fun b => b.elim (v i)
    (fun j => j.elim (p i) (fun x => x.val i))) (-coord (some i)) 0) ∪
  {(true, fun b => b.elim 0 (fun j => j.elim D (fun _ => 0)), -coord none, 0)} ∪
  {(true, fun b => b.elim 0 (fun j => j.elim (-(D:ℤ)) (fun _ => 0)), coord none, 1)}

def packZ (z : IntPt d) (j : ℤ) : Ix d → ℤ := fun k => k.elim j z
def packW (X : Finset (IntPt d)) (a t : ℝ) (w : IntPt d → ℝ) : Vars X → ℝ :=
  fun b => b.elim t (fun j => j.elim a (fun x => w x.val))

set_option maxHeartbeats 1200000 in
theorem violations_iff (X : Finset (IntPt d)) (p v z : IntPt d) (D : ℕ) (j : ℤ)
    (a t : ℝ) (w : IntPt d → ℝ) :
    sat (violations X p v D) (packZ z j) (packW X a t w) ↔
      Feas X p v z a t w ∧ ((j:ℝ) < D * a ∧ (D:ℝ) * a < j + 1) := by
  simp only [violations,sat_union,sat_many,sat_positive,eqn_iff,sat_one]
  simp [sign,
    val,valZ,packZ,packW,Option.forall,Option.elim, Fintype.sum_option,coord,
    ite_mul,neg_mul,sum_neg_distrib,Subtype.forall]
  have es : (∑ x : ↥X, w x.val) = ∑ x ∈ X, w x := sum_coe_sort X w
  have ec (i : Fin d) : (∑ x : ↥X, (x.val i : ℝ) * w x.val) = ∑ x ∈ X, w x * (x i : ℝ) := by
    rw [← sum_coe_sort X]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have eu : X.attach = (univ : Finset ↥X) := rfl
  simp only [eu,es,ec,Feas]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hw⟩,hs⟩,he⟩,hl⟩,hu⟩
    exact ⟨⟨ha,hw,by linarith,fun i => by linarith [he i]⟩,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hw,hs,he⟩,hl,hu⟩
    exact ⟨⟨⟨⟨⟨ha,hw⟩,by linarith⟩,fun i => by linarith [he i]⟩,by constructor <;> linarith⟩,
      by constructor <;> linarith⟩

def gridCheck (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  empty (violations X p v D)

lemma gap_iff (x : ℝ) : (∀ j : ℤ, ¬ ((j : ℝ) < x ∧ x < j + 1)) ↔ ∃ j : ℤ, x = j := by
  constructor
  · intro h
    exact ⟨⌊x⌋,le_antisymm (le_of_not_gt fun g => h _ ⟨g, Int.lt_floor_add_one _⟩) (Int.floor_le x)⟩
  · rintro ⟨i,rfl⟩ j ⟨hl,hu⟩
    have h : j < i := by exact_mod_cast hl
    have : i < j + 1 := by exact_mod_cast hu
    omega

theorem gridCheck_iff (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    gridCheck X p v D = true ↔ Grid X p v D := by
  rw [gridCheck,empty_iff]
  constructor
  · intro h z a t w hw
    apply (gap_iff _).mp
    intro j hj
    exact h (packZ z j) ⟨_, (violations_iff _ _ _ _ _ _ _ _ _).mpr ⟨hw,hj⟩⟩
  · rintro hg y ⟨r,hr⟩
    obtain ⟨w,hw⟩ := weight_ext X (fun x => r (some (some x)))
    let z : IntPt d := fun i => y (some i)
    have ey : y = packZ z (y none) := by funext i; cases i <;> rfl
    have er : r = packW X (r (some none)) (r none) w := by
      funext i
      rcases i with _|(_|j)
      · rfl
      · rfl
      · exact (hw j).symm
    rw [ey,er,violations_iff] at hr
    exact (gap_iff _).mpr (hg _ _ _ _ hr.1) _ hr.2

end AHSQ22.Effective

/-! ## 7. Existence of a common denominator for every valid ray -/

namespace AHSQ22.Effective
open Finset

/- The geometric normalization is needed in the completeness proof only.
No unimodular matrix has to be guessed by the executable checker. -/
set_option maxHeartbeats 1400000 in
theorem transfer {m : ℕ} (X : Finset (IntPt (1+m))) (p v : IntPt (1+m))
    (T : UnimodularAffine (1+m)) (M : ℕ)
    (hT : ∀ k : ℕ, T.applyI (linePt p v k) =
      rayPt (headI (T.applyI p)) M (tailI (T.applyI p)) k)
    {z : IntPt (1+m)} {a t : ℝ} {w : IntPt (1+m) → ℝ}
    (hw : Feas X p v z a t w) :
    ∃ w', InWeightPoly (X.image T.applyI) (tailI (T.applyI p))
      (tailI (T.applyI z)) a w' := by
  obtain ⟨ha,hw,hs,he⟩ := hw
  let u := fun y => w (T.symmI y)
  have hu (x : IntPt (1+m)) : u (T.applyI x) = w x := by simp [u, T.symmI_applyI]
  have hinj : Set.InjOn T.applyI ↑X := T.applyI_injective.injOn
  refine ⟨u,ha,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hu y).symm ▸ hw _ hy
  · rw [sum_image hinj]
    simp only [hu]
    exact hs
  · intro j
    let i := Fin.natAdd 1 j
    have ev : ∑ l, (T.mat i l : ℝ) * (v l : ℝ) = 0 := by
      have h1 := congrFun (congrArg tailI (hT 1)) j
      rw [rayPt,tailI_consI] at h1
      change (∑ l, T.mat i l * (p l + (↑(1:ℕ) : ℤ) * v l)) + T.shift i =
        (∑ l, T.mat i l * p l) + T.shift i at h1
      simp only [Nat.cast_one,one_mul,mul_add,sum_add_distrib] at h1
      have h2 : ∑ l, T.mat i l * v l = 0 := by linear_combination h1
      exact_mod_cast h2
    rw [sum_image hinj]
    simp only [hu]
    let r := fun l => (T.mat i l : ℝ)
    let F := fun x : IntPt (1+m) => ∑ l, r l * (x l : ℝ)
    have hm (x : IntPt (1+m)) : (tailI (T.applyI x) j : ℝ) = F x + T.shift i := by
      simp [tailI, UnimodularAffine.applyI, i, F, r]
    simp only [hm, mul_add, sum_add_distrib, ← sum_mul]
    have em : a * F p + ∑ x ∈ X, w x * F x + t * ∑ l, r l * (v l : ℝ) = F z := by
      unfold F
      simp only [mul_sum]
      rw [show (∑ x ∈ X, ∑ l, w x * (r l * (x l : ℝ))) =
           ∑ l, ∑ x ∈ X, w x * (r l * (x l : ℝ)) from sum_comm]
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro l _
      have es : ∑ x ∈ X, w x * (r l * (x l : ℝ)) = r l * ∑ x ∈ X, w x * (x l : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [es]
      linear_combination r l * he l
    change ∑ l, r l * (v l : ℝ) = 0 at ev
    rw [ev, mul_zero, add_zero] at em
    linear_combination em + (T.shift i : ℝ) * hs

variable {d : ℕ}

def Rigid (X : Finset (IntPt d)) (p v : IntPt d) : Prop :=
  ∀ z a t w b s u, Feas X p v z a t w → Feas X p v z b s u → a = b

lemma clear_den {D : ℕ} {x : ℚ} (h : x.den ∣ D) :
    ∃ j : ℤ, (D : ℝ) * (x : ℝ) = j := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨x.num * k, ?_⟩
  have he : (x : ℝ) * (x.den : ℝ) = x.num := by exact_mod_cast x.mul_den_eq_num
  push_cast
  linear_combination (k : ℝ) * he

theorem ray_grid (X : Finset (IntPt d)) (p v : IntPt d) (hv : v ≠ 0)
    (hr : ∀ k : ℕ, IsObserver X (linePt p v k)) :
    Rigid X p v ∧ ∃ D : ℕ, 0 < D ∧ Grid X p v D := by
  have hd : 0 < d := by
    by_contra! h
    exact hv (funext fun i => False.elim (by have := i.isLt; omega))
  obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d-1, by omega⟩
  obtain ⟨T,M,hM,hT⟩ := ray_normalize p v hv
  let Y := X.image T.applyI
  let c := tailI (T.applyI p)
  let b := headI (T.applyI p)
  have hy : ∀ k : ℕ, IsObserver Y (rayPt b M c k) := by
    intro k
    rw [show rayPt b M c k = _ from (hT k).symm]
    exact (T.isObserver_iff_map X _).mp (hr k)
  obtain ⟨hc,Z,hZ,specs,_⟩ := (ray_test_iff Y c b M hM (fun k => (hy k).1)).mp hy
  constructor
  · intro z a t w a' t' w' h h'
    obtain ⟨u,hu⟩ := transfer X p v T M hT h
    obtain ⟨u',hu'⟩ := transfer X p v T M hT h'
    exact hc _ _ _ _ _ hu hu'
  let den := fun j : ↥Z => (specs j j.property).lam0.den
  refine ⟨∏ j, den j, prod_pos fun j _ => Rat.den_pos _, ?_⟩
  intro z a t w h
  obtain ⟨u,hu⟩ := transfer X p v T M hT h
  let i : ↥Z := ⟨tailI (T.applyI z), hZ _ _ _ hu⟩
  rw [(specs i i.property).hlam_const _ _ hu]
  exact clear_den (dvd_prod_of_mem den (mem_univ i))
end AHSQ22.Effective

/-! ## 8. Testing an entire arithmetic ray -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ} {X : Finset (IntPt d)} {p v z : IntPt d}

lemma point_weight {x : IntPt d} (hx : x ∈ X) (r : ℝ) (g : IntPt d → ℝ) :
    (∑ y ∈ X, (if x = y then r else (0:ℝ)) * g y) = r * g x := by
  simp [ite_mul,hx]

lemma clean_obs (hX : IsLatticeConvex X) (h : Grid X p 0 1) : IsObserver X p := by
  have hp : p ∉ X := by
    intro hx
    have hf : Feas X p 0 p (1/2) 0 (fun x => if p = x then 1/2 else 0) := by
      refine ⟨by norm_num, fun x _ => ?_, ?_, fun i => ?_⟩
      · dsimp only; split <;> norm_num
      · simp [hx]; norm_num
      · rw [point_weight hx (1/2) (fun x => (x i : ℝ))]
        ring
    obtain ⟨j,hj⟩ := h _ _ _ _ hf
    have := (gap_iff _).mpr (show ∃ n : ℤ, ((1:ℕ):ℝ) * (1/2) = n from ⟨j,hj⟩) 0
    norm_num at this
  refine ⟨hp, fun y hy => ?_⟩
  obtain ⟨a,w,ha,hw,hs,he⟩ := (inConvHull_insert_iff X p hp _).mp hy
  have hf : Feas X p 0 y a 0 w :=
    ⟨ha,hw,hs,fun i => by simpa only [zero_mul,add_zero,coePt] using he i⟩
  obtain ⟨j,hj⟩ := h _ _ _ _ hf
  simp only [Nat.cast_one,one_mul] at hj
  have hj0 : (0:ℝ) ≤ j := hj ▸ ha
  have hj1 : (j:ℝ) ≤ 1 := by linarith [sum_nonneg hw]
  have h0 : 0 ≤ j := by exact_mod_cast hj0
  have h1 : j ≤ 1 := by exact_mod_cast hj1
  rcases (show j = 0 ∨ j = 1 by omega) with e|e
  · have ha0 : a = 0 := by simp [hj,e]
    apply mem_insert_of_mem
    apply hX y
    rw [inConvHull_iff_mem_convexHull]
    apply mem_hull_of_weights X w hw (by linarith)
    intro i
    simpa only [ha0, zero_mul,zero_add] using he i
  · have ha1 : a = 1 := by simp [hj,e]
    have hw0 := (sum_eq_zero_iff_of_nonneg hw).mp (show ∑ x ∈ X, w x = 0 by linarith)
    apply mem_insert.mpr
    left
    apply coePt_injective
    funext i
    have es : ∑ x ∈ X, w x * (x i : ℝ) = 0 :=
      sum_eq_zero fun x hx => by rw [hw0 x hx,zero_mul]
    have hi := he i
    rw [ha1,one_mul,es,add_zero] at hi
    exact hi.symm

lemma lift_feas {a t : ℝ} {w : IntPt d → ℝ} {k : ℕ}
    (h : Feas X (linePt p v k) 0 z a t w) :
    Feas X p v z a (a*k) w := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun i => ?_⟩
  have e := h.2.2.2 i
  simp only [linePt, Pi.zero_apply,Int.cast_zero,mul_zero,add_zero,Int.cast_add,
    Int.cast_mul, Int.cast_natCast] at e
  linear_combination e

lemma ray_clean (hr : ∀ k : ℕ, IsObserver X (linePt p v k)) (hg : Rigid X p v)
    (k : ℕ) : Grid X (linePt p v k) 0 1 := by
  intro z a t w h
  have hf := lift_feas h
  have hz := (hr k).2 z ((inConvHull_insert_iff X _ (hr k).1 _).mpr
    ⟨a,w,h.1,h.2.1,h.2.2.1,fun i => by simpa [coePt] using h.2.2.2 i⟩)
  rcases mem_insert.mp hz with rfl|hz
  · have f : Feas X p v (linePt p v k) 1 k 0 := by
      refine ⟨by norm_num,by simp,by simp,fun i => ?_⟩
      simp [linePt]
    exact ⟨1, by rw [hg _ _ _ _ _ _ _ hf f]; norm_num⟩
  · have f : Feas X p v z 0 0 (fun x => if z = x then 1 else 0) := by
      refine ⟨le_refl _, fun x _ => ?_, by simp [hz],fun i => ?_⟩
      · dsimp only; split <;> norm_num
      · rw [point_weight hz 1 (fun x => (x i : ℝ))]
        ring
    exact ⟨0, by rw [hg _ _ _ _ _ _ _ hf f]; norm_num⟩

/-- Subtract an integral multiple of the step and return to the tested
residue. This is valid even when p is not primitive or v is not primitive. -/
lemma period_clean {D : ℕ} (hg : Grid X p v D)
    (hc : ∀ k : ℕ, k < D → Grid X (linePt p v k) 0 1) (hD : 0 < D)
    (k : ℕ) : Grid X (linePt p v k) 0 1 := by
  intro z a t w h
  obtain ⟨j,hj⟩ := hg _ _ _ _ (lift_feas h)
  let z' : IntPt d := fun i => z i - j * (k / D : ℕ) * v i
  refine hc (k % D) (Nat.mod_lt _ hD) z' a 0 w
    ⟨h.1,h.2.1,h.2.2.1,fun i => ?_⟩
  have e := h.2.2.2 i
  have ek : ((k % D : ℕ) : ℝ) + D * ((k / D : ℕ) : ℝ) = k := by
    exact_mod_cast Nat.mod_add_div k D
  simp only [linePt, z', Pi.zero_apply,Int.cast_zero,mul_zero,add_zero,Int.cast_add,
    Int.cast_mul,Int.cast_natCast,Int.cast_sub] at e ⊢
  linear_combination e + a * (v i : ℝ) * ek - ((k / D : ℕ) : ℝ) * (v i : ℝ) * hj

def ticket (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  decide (0 < D) && gridCheck X p v D &&
    decide (∀ k ∈ range D, gridCheck X (linePt p v k) 0 1 = true)

theorem ticket_iff (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    ticket X p v D = true ↔ (0 < D ∧ Grid X p v D) ∧
      ∀ k : ℕ, k < D → Grid X (linePt p v k) 0 1 := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq,mem_range,gridCheck_iff]

theorem ticket_exact (hX : IsLatticeConvex X) (hv : v ≠ 0) :
    (∃ D, ticket X p v D = true) ↔ ∀ k : ℕ, IsObserver X (linePt p v k) := by
  constructor
  · rintro ⟨D,h⟩ k
    obtain ⟨⟨hD,hg⟩,hc⟩ := (ticket_iff X p v D).mp h
    exact clean_obs hX (period_clean hg hc hD k)
  · intro h
    obtain ⟨hg,D,hD,hd⟩ := ray_grid X p v hv h
    exact ⟨D,(ticket_iff _ _ _ _).mpr ⟨⟨hD,hd⟩,fun k _ => ray_clean h hg k⟩⟩

/-- Test whether k gives a counterexample or certifies a valid denominator. Both tests can fail at k. -/
def rayStop (X : Finset (IntPt d)) (p v : IntPt d) (k : ℕ) : Bool :=
  !obsCheck X (linePt p v k) || ticket X p v k

theorem rayStops (hX : IsLatticeConvex X) (p : IntPt d) (hv : v ≠ 0) :
    ∃ k, rayStop X p v k = true := by
  by_cases h : ∀ k : ℕ, IsObserver X (linePt p v k)
  · obtain ⟨D,hD⟩ := (ticket_exact hX hv).mpr h
    exact ⟨D,by simp [rayStop,hD]⟩
  · push Not at h
    obtain ⟨k,hk⟩ := h
    have he : obsCheck X (linePt p v k) ≠ true := mt (obsCheck_iff _ _).mp hk
    exact ⟨k,by simp [rayStop,Bool.eq_false_iff.mpr he]⟩

def rayDecision (X : Finset (IntPt d)) (hX : IsLatticeConvex X)
    (p v : IntPt d) (hv : v ≠ 0) : Bool :=
  ticket X p v (Nat.find (rayStops hX p hv))

theorem rayDecision_iff (hX : IsLatticeConvex X) (hv : v ≠ 0) :
    rayDecision X hX p v hv = true ↔ ∀ k : ℕ, IsObserver X (linePt p v k) := by
  constructor
  · exact fun h => (ticket_exact hX hv).mp ⟨_,h⟩
  · intro h
    have g := Nat.find_spec (rayStops hX p hv)
    rw [rayStop, (obsCheck_iff _ _).mpr (h _)] at g
    exact g

end AHSQ22.Effective

/-! ## 9. Computing and verifying the two possible outputs -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

abbrev Answer (d : ℕ) := Finset (IntPt d) ⊕ (IntPt d × IntPt d)

/-- A finite answer specifies the set exactly. An infinite answer gives
a starting point and a nonzero direction valid at every natural index. -/
def Valid (X : Finset (IntPt d)) : Answer d → Prop
  | .inl O => ObsSet X = ↑O
  | .inr (p,v) => v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p v k)

def radius (p : IntPt d) : ℕ := univ.sup fun i => (p i).natAbs

def box (d n : ℕ) : Finset (IntPt d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma in_box {p : IntPt d} {n : ℕ} (h : radius p ≤ n) : p ∈ box d n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  rw [mem_Icc]
  have he := (le_sup (f := fun i => (p i).natAbs) (mem_univ j)).trans h
  omega

def inside (X : Finset (IntPt d)) (n : ℕ) : Finset (IntPt d) :=
  (box d n).filter (fun p => obsCheck X p = true)

def pairs (d n : ℕ) : List (IntPt d × IntPt d) :=
  (order ↥(box d n ×ˢ box d n)).map Subtype.val

def goodDir (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (r : IntPt d × IntPt d) : Bool :=
  if hv : r.2 ≠ 0 then rayDecision X hX r.1 r.2 hv else false

lemma goodDir_iff (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (r : IntPt d × IntPt d) :
    goodDir X hX r = true ↔ Valid X (.inr r) := by
  unfold goodDir
  split
  · rename_i hv
    rw [rayDecision_iff]
    exact ⟨fun h => ⟨hv,h⟩, fun h => h.2⟩
  · rename_i hv
    exact ⟨by simp, fun h => (hv h.1).elim⟩

def stage (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (n : ℕ) : Option (Answer d) :=
  if covers X (inside X n) then some (.inl (inside X n))
  else ((pairs d n).find? (goodDir X hX)).map Sum.inr

lemma stage_sound (X : Finset (IntPt d)) (hX : IsLatticeConvex X)
    (n : ℕ) {a : Answer d} (e : stage X hX n = some a) : Valid X a := by
  unfold stage at e
  split at e
  · rename_i hc
    obtain rfl := Option.some.inj e
    exact obs_eq_of_cover X (inside X n)
      (fun q hq => (obsCheck_iff _ _).mp (mem_filter.mp hq).2) ((covers_iff _ _).mp hc)
  · obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (goodDir_iff X hX r).mp (List.find?_some hr)

theorem stage_stops (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ∃ n, (stage X hX n).isSome = true := by
  obtain ⟨hf,hi⟩ := ahs_q22_certificates X hX
  rcases (ObsSet X).finite_or_infinite with h|h
  · obtain ⟨O,hO,hc⟩ := hf.mp h
    let n := O.sup radius
    have hs : O ⊆ inside X n := by
      intro q hq
      exact mem_filter.mpr ⟨in_box (le_sup hq),(obsCheck_iff _ _).mpr (hO q hq)⟩
    have hc' : covers X (inside X n) = true := by
      apply (covers_iff _ _).mpr
      intro y
      rcases hc y with hy|⟨q,hq,e⟩
      · exact Or.inl hy
      · exact Or.inr ⟨q,hs hq,e⟩
    exact ⟨n,by simp [stage,hc']⟩
  · obtain ⟨p,v,hv,hr⟩ := hi.mp h
    let n := radius p + radius v
    have hpv : (p,v) ∈ box d n ×ˢ box d n :=
      mem_product.mpr ⟨in_box (Nat.le_add_right _ _), in_box (Nat.le_add_left _ _)⟩
    have hm : (p,v) ∈ pairs d n :=
      List.mem_map.mpr ⟨⟨(p,v),hpv⟩,mem_order _,rfl⟩
    refine ⟨n,?_⟩
    unfold stage
    split
    · rfl
    · rw [Option.isSome_map,List.find?_isSome]
      exact ⟨(p,v),hm,(goodDir_iff _ _ _).mpr ⟨hv,hr⟩⟩

/-- Total witness-producing algorithm. The proofs used by Nat.find and
Option.get are erased. The search predicates are executable Booleans. -/
def solve (X : Finset (IntPt d)) (hX : IsLatticeConvex X) : Answer d :=
  (stage X hX (Nat.find (stage_stops X hX))).get (Nat.find_spec (stage_stops X hX))

theorem ahs_q22_decision (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    Valid X (solve X hX) :=
  stage_sound X hX _ (Option.some_get (Nat.find_spec (stage_stops X hX))).symm

def finiteDecision (X : Finset (IntPt d)) (hX : IsLatticeConvex X) : Bool :=
  (solve X hX).isLeft

theorem finiteDecision_iff (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    finiteDecision X hX = true ↔ (ObsSet X).Finite := by
  have hs := ahs_q22_decision X hX
  unfold finiteDecision
  cases he : solve X hX with
  | inl O =>
    rw [he] at hs
    change ObsSet X = ↑O at hs
    exact ⟨fun _ => hs.symm ▸ O.finite_toSet,fun _ => rfl⟩
  | inr r =>
    rw [he] at hs
    have hinf : (ObsSet X).Infinite := hasArithRay_imp_infinite ⟨r.1,r.2,hs.1,hs.2⟩
    exact ⟨by simp,fun h => (hinf.not_finite h).elim⟩

def decideObservers (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    Decidable (ObsSet X).Finite :=
  decidable_of_iff (finiteDecision X hX = true) (finiteDecision_iff X hX)

/-- No promise or proof argument at the public input boundary. -/
def run (X : Finset (IntPt d)) : Option (Answer d) :=
  if h : convexCheck X = true then some (solve X ((convexCheck_iff X).mp h)) else none

theorem run_spec (X : Finset (IntPt d)) :
    (run X = none ↔ ¬IsLatticeConvex X) ∧
    ∀ a, run X = some a → IsLatticeConvex X ∧ Valid X a := by
  unfold run
  split
  · rename_i h
    have hx := (convexCheck_iff X).mp h
    refine ⟨by simp [hx],?_⟩
    intro a ha
    obtain rfl := Option.some.inj ha
    exact ⟨hx,ahs_q22_decision X hx⟩
  · rename_i h
    have hx := mt (convexCheck_iff X).mpr h
    simp [hx]

end AHSQ22.Effective

/-! ## 10. The public decision theorem and the four-dimensional example -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

/-- The two outcomes at the public API, with the output witnesses retained. -/
theorem ahs_q22_all_dims (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((ObsSet X).Finite ↔ ∃ O, run X = some (.inl O) ∧ ObsSet X = ↑O) ∧
    ((ObsSet X).Infinite ↔ ∃ p v, run X = some (.inr (p,v)) ∧ v ≠ 0 ∧
      ∀ k : ℕ, IsObserver X (linePt p v k)) := by
  have e : run X = some (solve X hX) := by
    simp [run, (convexCheck_iff X).mpr hX]
  have hs := ahs_q22_decision X hX
  constructor
  · constructor
    · intro hf
      cases he : solve X hX with
      | inl O => rw [he] at hs e; exact ⟨O,e,hs⟩
      | inr r =>
        rw [he] at hs
        exact (hasArithRay_imp_infinite (S := ObsSet X) ⟨r.1,r.2,hs.1,hs.2⟩ hf).elim
    · rintro ⟨O,_,ho⟩
      rw [ho]
      exact O.finite_toSet
  · constructor
    · intro hi
      cases he : solve X hX with
      | inl O =>
        rw [he] at hs
        change ObsSet X = ↑O at hs
        rw [hs] at hi
        exact (hi O.finite_toSet).elim
      | inr r => rw [he] at hs e; exact ⟨r.1,r.2,e,hs⟩
    · rintro ⟨p,v,_,hv,hr⟩
      exact hasArithRay_imp_infinite ⟨p,v,hv,hr⟩

def dotI (u x : IntPt d) : ℤ := ∑ i, u i * x i

/-- Width of the convex hull in the lattice. Linear extrema occur on X.
The first clause is the lower bound in every nonzero integral direction.
The second exhibits one direction attaining the upper bound. -/
def HasLatticeWidth (X : Finset (IntPt d)) (w : ℤ) : Prop :=
  (∀ u : IntPt d, u ≠ 0 → ∃ x ∈ X, ∃ y ∈ X, w ≤ dotI u x - dotI u y) ∧
    ∃ u : IntPt d, u ≠ 0 ∧ ∀ x ∈ X, ∀ y ∈ X, dotI u x - dotI u y ≤ w

def axis (i : Fin d) (z : ℤ) : IntPt d := fun j => if i = j then z else 0

lemma dot_axis (u : IntPt d) (i : Fin d) (z : ℤ) :
    dotI u (axis i z) = u i * z := by
  simp [dotI,axis,mul_ite]

theorem width_twoDelta4 : HasLatticeWidth twoDelta4 2 := by
  constructor
  · intro u hu
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    have hx : axis i 2 ∈ twoDelta4 := by
      rw [mem_twoDelta4_iff]
      fin_cases i <;> norm_num [axis]
    have h0 : (0 : IntPt 4) ∈ twoDelta4 := by simp [mem_twoDelta4_iff]
    have he : dotI u 0 = 0 := by simp [dotI]
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨0,h0,_,hx,by rw [he,dot_axis]; omega⟩
    · exact ⟨_,hx,0,h0,by rw [he,dot_axis]; omega⟩
  · refine ⟨axis 0 1,?_,?_⟩
    · intro h
      have := congrFun h 0
      simp [axis] at this
    · intro x hx y hy
      rw [mem_twoDelta4_iff] at hx hy
      simp [axis,dotI,ite_mul]
      omega

theorem example_4d :
    twoDelta4.card = 15 ∧ IsLatticeConvex twoDelta4 ∧ HasLatticeWidth twoDelta4 2 ∧
    HasArithLine (ObsSet twoDelta4) ∧ (ObsSet twoDelta4).Infinite ∧
    ∃ p v, run twoDelta4 = some (.inr (p,v)) ∧ v ≠ 0 ∧
      ∀ k : ℕ, IsObserver twoDelta4 (linePt p v k) :=
  ⟨by decide +kernel,twoDelta4_latticeConvex,width_twoDelta4,
    twoDelta4_arith_line,twoDelta4_infinite_obs,
    (ahs_q22_all_dims _ twoDelta4_latticeConvex).2.mp twoDelta4_infinite_obs⟩

end AHSQ22.Effective
