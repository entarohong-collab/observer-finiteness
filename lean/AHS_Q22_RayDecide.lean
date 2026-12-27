module

public import AHS_Q22_Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

@[expose] public section


namespace AHSQ22

open scoped BigOperators

/-! ### Part A of Question 22: Exact Finite-Time Decidability of Arithmetic Rays in All Dimensions d = 1 + m -/

/-- Split coordinates in Z^(1 + m): head coordinate x_0 in Z and tail vector in Z^m. -/
def headI {m : ℕ} (x : IntPt (1 + m)) : ℤ := x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩)
def tailI {m : ℕ} (x : IntPt (1 + m)) : IntPt m := fun j => x (Fin.natAdd 1 j)
def consI {m : ℕ} (a : ℤ) (c : IntPt m) : IntPt (1 + m) :=
  Fin.addCases (fun _ : Fin 1 => a) c

lemma headI_consI {m : ℕ} (a : ℤ) (c : IntPt m) : headI (consI a c) = a := by
  unfold headI consI
  rw [Fin.addCases_left]

lemma tailI_consI {m : ℕ} (a : ℤ) (c : IntPt m) : tailI (consI a c) = c := by
  funext j
  unfold tailI consI
  rw [Fin.addCases_right]

lemma consI_head_tail {m : ℕ} (x : IntPt (1 + m)) : consI (headI x) (tailI x) = x := by
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    subst hi
    unfold consI headI
    rw [Fin.addCases_left]
  · unfold consI tailI
    rw [Fin.addCases_right]

/-- Unimodular-normalized arithmetic ray p0 + k * (M, 0, ..., 0) in Z^(1 + m). -/
def rayPt {m : ℕ} (a0 : ℤ) (M : ℕ) (c : IntPt m) (k : ℕ) : IntPt (1 + m) :=
  consI (a0 + (k : ℤ) * (M : ℤ)) c

/-- Feasible weight vector in Lambda(z'') for the projection onto the last m coordinates. -/
def InWeightPoly {m : ℕ} (X : Finset (IntPt (1 + m))) (c z'' : IntPt m)
    (w0 : ℝ) (wt : IntPt (1 + m) → ℝ) : Prop :=
  0 ≤ w0 ∧ (∀ x ∈ X, 0 ≤ wt x) ∧ w0 + ∑ x ∈ X, wt x = 1 ∧
  (∀ j : Fin m, w0 * (c j : ℝ) + ∑ x ∈ X, wt x * (tailI x j : ℝ) = (z'' j : ℝ))

/-- Theorem 6 (Growing Fiber Breaks Any Arithmetic Ray):
    If over some projection lattice point z'' in Z^m there exist two feasible weight vectors
    in Lambda(z'') with strictly different ray-weights w0_min < w0_max, then for sufficiently
    large k the fiber over z'' contains more than |X| + 1 integer points, so rayPt(k) cannot
    be an observer for all k in N. -/
theorem growing_fiber_breaks_ray {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (hM : 0 < M) (c z'' : IntPt m)
    (w0_1 w0_2 : ℝ) (wt1 wt2 : IntPt (1 + m) → ℝ)
    (h1 : InWeightPoly X c z'' w0_1 wt1)
    (h2 : InWeightPoly X c z'' w0_2 wt2)
    (hlt : w0_1 < w0_2) :
    ¬ ∀ k : ℕ, IsObserver X (rayPt a0 M c k) := by
  intro hall
  let x1_base : ℝ := ∑ x ∈ X, wt1 x * (headI x : ℝ)
  let x2_base : ℝ := ∑ x ∈ X, wt2 x * (headI x : ℝ)
  have hdiff_pos : 0 < w0_2 - w0_1 := sub_pos.mpr hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Choose k : N large enough that (w0_2 - w0_1) * (a0 + k * M) + (x2_base - x1_base) > X.card + 2
  let target : ℝ := ((X.card : ℝ) + 3 - (x2_base - x1_base)) / ((w0_2 - w0_1) * (M : ℝ)) - (a0 : ℝ) / (M : ℝ)
  let k : ℕ := Int.toNat (⌈max target 0⌉ + 1)
  have hk_ge : target < (k : ℝ) := by
    have h0 : 0 ≤ ⌈max target 0⌉ + 1 := by
      have : (0 : ℤ) ≤ ⌈max target 0⌉ := Int.ceil_nonneg (le_max_right target 0)
      omega
    have hk_cast : (k : ℝ) = ((⌈max target 0⌉ + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    have hceil : target ≤ (⌈max target 0⌉ : ℝ) := le_trans (le_max_left target 0) (Int.le_ceil _)
    push_cast at hk_cast
    linarith
  let yk : IntPt (1 + m) := rayPt a0 M c k
  have hobs_k := hall k
  let ak : ℝ := (a0 : ℝ) + (k : ℝ) * (M : ℝ)
  let L : ℝ := w0_1 * ak + x1_base
  let U : ℝ := w0_2 * ak + x2_base
  have hgap : (X.card : ℝ) + 3 < U - L := by
    have hprod_pos : 0 < (w0_2 - w0_1) * (M : ℝ) := mul_pos hdiff_pos hM_pos
    have hmul := mul_lt_mul_of_pos_right hk_ge hprod_pos
    have hsimp : target * ((w0_2 - w0_1) * (M : ℝ)) =
        (X.card : ℝ) + 3 - (x2_base - x1_base) - (w0_2 - w0_1) * (a0 : ℝ) := by
      dsimp only [target]
      field_simp [ne_of_gt hdiff_pos, ne_of_gt hM_pos]
    rw [hsimp] at hmul
    dsimp only [U, L, ak]
    linarith
  -- Every integer n in [ceil L, ceil L + X.card + 1] satisfies L <= n <= U,
  -- giving X.card + 2 distinct integer points in conv(X union {yk}), contradicting |insert yk X| <= X.card + 1.
  let n0 : ℤ := ⌈L⌉
  have hseg_in : ∀ t : Fin (X.card + 2),
      InConvHull ((insert yk X).image coePt) (coePt (consI (n0 + (t.val : ℤ)) z'')) := by
    intro t
    rw [inConvHull_insert_iff X yk hobs_k.1]
    have ht_lo : L ≤ ((n0 + (t.val : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil L, Nat.cast_nonneg (α := ℝ) t.val]
    have ht_hi : ((n0 + (t.val : ℤ) : ℤ) : ℝ) ≤ U := by
      have hn0_lt : (n0 : ℝ) < L + 1 := Int.ceil_lt_add_one L
      have ht_le : (t.val : ℝ) ≤ (X.card : ℝ) + 1 := by
        have : t.val ≤ X.card + 1 := Nat.lt_succ_iff.mp t.isLt
        exact_mod_cast this
      push_cast
      linarith
    have hUL_pos : 0 < U - L := by linarith [Nat.cast_nonneg (α := ℝ) X.card]
    let θ : ℝ := (((n0 + (t.val : ℤ) : ℤ) : ℝ) - L) / (U - L)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_lo) (le_of_lt hUL_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
    refine ⟨(1 - θ) * w0_1 + θ * w0_2, fun x => (1 - θ) * wt1 x + θ * wt2 x, ?_, ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) h1.1) (mul_nonneg hθ0 h2.1)
    · intro x hx
      exact add_nonneg (mul_nonneg (by linarith) (h1.2.1 x hx)) (mul_nonneg hθ0 (h2.2.1 x hx))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have s1 := h1.2.2.1; have s2 := h2.2.2.1
      nlinarith
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
        subst hi
        have hyk0 : (yk (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) = ak := by
          change (headI (rayPt a0 M c k) : ℝ) = ak
          rw [rayPt, headI_consI]; push_cast [ak]; rfl
        have hcons0 : coePt (consI (n0 + (t.val : ℤ)) z'') (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) =
            ((n0 + (t.val : ℤ) : ℤ) : ℝ) := by
          change (headI (consI (n0 + (t.val : ℤ)) z'') : ℝ) = _
          rw [headI_consI]
        rw [hyk0, hcons0]
        have hsum_split : ∑ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) =
            (1 - θ) * x1_base + θ * x2_base := by
          have : ∀ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) =
              (1 - θ) * (wt1 x * (headI x : ℝ)) + θ * (wt2 x * (headI x : ℝ)) := by
            intro x _; unfold headI; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_split]
        have hcomb : ((1 - θ) * w0_1 + θ * w0_2) * ak + ((1 - θ) * x1_base + θ * x2_base) =
            L + θ * (U - L) := by dsimp only [L, U]; ring
        rw [hcomb]
        dsimp only [θ]
        field_simp [ne_of_gt hUL_pos]
        ring
      · have hykj : (yk (Fin.natAdd 1 j) : ℝ) = (c j : ℝ) := by
          change (tailI (rayPt a0 M c k) j : ℝ) = (c j : ℝ)
          rw [rayPt, tailI_consI]
        have hconsj : coePt (consI (n0 + (t.val : ℤ)) z'') (Fin.natAdd 1 j) = (z'' j : ℝ) := by
          change (tailI (consI (n0 + (t.val : ℤ)) z'') j : ℝ) = (z'' j : ℝ)
          rw [tailI_consI]
        rw [hykj, hconsj]
        have hsum_split : ∑ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.natAdd 1 j) : ℝ) =
            (1 - θ) * (∑ x ∈ X, wt1 x * (tailI x j : ℝ)) + θ * (∑ x ∈ X, wt2 x * (tailI x j : ℝ)) := by
          have : ∀ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.natAdd 1 j) : ℝ) =
              (1 - θ) * (wt1 x * (tailI x j : ℝ)) + θ * (wt2 x * (tailI x j : ℝ)) := by
            intro x _; unfold tailI; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_split]
        have hj1 := h1.2.2.2 j
        have hj2 := h2.2.2.2 j
        nlinarith
  let f : Fin (X.card + 2) → IntPt (1 + m) := fun t => consI (n0 + (t.val : ℤ)) z''
  have hf_inj : Function.Injective f := by
    intro t1 t2 hfeq
    have h0 := congrArg headI hfeq
    simp only [f, headI_consI] at h0
    ext
    omega
  have hf_mem : ∀ t, f t ∈ insert yk X := fun t => hobs_k.2 (f t) (hseg_in t)
  have hcard : X.card + 2 ≤ (insert yk X).card := by
    calc
      X.card + 2 = (Finset.univ : Finset (Fin (X.card + 2))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (insert yk X).card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hf_mem t)
  have hcard_ins : (insert yk X).card ≤ X.card + 1 := Finset.card_insert_le yk X
  omega

/-- Exact constant-slope rational fiber bounds over a projection lattice point z'' in Z^m. -/
structure ConstantFiberSpec {m : ℕ} (X : Finset (IntPt (1 + m))) (c z'' : IntPt m) where
  lam0 : ℚ
  L : ℚ
  U : ℚ
  hlam_const : ∀ w0 wt, InWeightPoly X c z'' w0 wt → w0 = (lam0 : ℝ)
  hLU_bound : ∀ w0 wt, InWeightPoly X c z'' w0 wt →
    (L : ℝ) ≤ ∑ x ∈ X, wt x * (headI x : ℝ) ∧ ∑ x ∈ X, wt x * (headI x : ℝ) ≤ (U : ℝ)
  hL_attained : ∃ wt, InWeightPoly X c z'' (lam0 : ℝ) wt ∧ ∑ x ∈ X, wt x * (headI x : ℝ) = (L : ℝ)
  hU_attained : ∃ wt, InWeightPoly X c z'' (lam0 : ℝ) wt ∧ ∑ x ∈ X, wt x * (headI x : ℝ) = (U : ℝ)

/-- Finite decidable condition for a single constant-slope fiber over z'' != c with lam0 > 0:
    over one full period q = (lam0 * M).den, the shifted rational interval contains no integer. -/
def MovingFiberClean (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) : Prop :=
  ∀ k : Fin (lam0 * (M : ℚ)).den,
    ⌊lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U⌋ <
    ⌈lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L⌉

instance (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) : Decidable (MovingFiberClean a0 M lam0 L U) := by
  unfold MovingFiberClean
  infer_instance

/-- Finite decidable condition for a fixed fiber (lam0 = 0):
    every integer x1 in [ceil L, floor U] satisfies (x1, z'') in X. -/
def FixedFiberClean {m : ℕ} (X : Finset (IntPt (1 + m))) (z'' : IntPt m) (L U : ℚ) : Prop :=
  ∀ x1 ∈ Finset.Icc ⌈L⌉ ⌊U⌋, consI x1 z'' ∈ X

instance {m : ℕ} (X : Finset (IntPt (1 + m))) (z'' : IntPt m) (L U : ℚ) :
    Decidable (FixedFiberClean X z'' L U) := by
  unfold FixedFiberClean
  infer_instance

/-- Periodicity lemma: MovingFiberClean holds over Fin q iff the shifted interval avoids Z for all k in N. -/
theorem movingFiberClean_iff_forall_nat (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) :
    MovingFiberClean a0 M lam0 L U ↔
      ∀ (k : ℕ) (x1 : ℤ),
        ¬ ((lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + (L : ℝ) ≤ (x1 : ℝ) ∧
           (x1 : ℝ) ≤ (lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + (U : ℝ)) := by
  let step : ℚ := lam0 * (M : ℚ)
  let q : ℕ := step.den
  have hq_pos : 0 < q := step.pos
  have hstep_q : (q : ℚ) * step = (step.num : ℚ) := by
    have h := Rat.mul_den_eq_num step
    have hq_eq : (q : ℚ) = (step.den : ℚ) := rfl
    rw [hq_eq, mul_comm]
    exact_mod_cast h
  constructor
  · intro hclean k x1 ⟨hlo, hhi⟩
    let r : ℕ := k % q
    let t : ℕ := k / q
    have hr_lt : r < q := Nat.mod_lt k hq_pos
    have hk_eq : k = q * t + r := (Nat.div_add_mod k q).symm
    let x1' : ℤ := x1 - (t : ℤ) * step.num
    have hshift : (lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) =
        (lam0 : ℝ) * ((a0 : ℝ) + (r : ℝ) * (M : ℝ)) + ((t : ℤ) * step.num : ℤ) := by
      have hkQ : lam0 * ((a0 : ℚ) + (k : ℚ) * (M : ℚ)) =
          lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + ((t : ℤ) * step.num : ℚ) := by
        have hk_cast : (k : ℚ) = (q : ℚ) * (t : ℚ) + (r : ℚ) := by exact_mod_cast hk_eq
        rw [hk_cast]
        calc
          lam0 * ((a0 : ℚ) + ((q : ℚ) * (t : ℚ) + (r : ℚ)) * (M : ℚ))
            = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + (t : ℚ) * ((q : ℚ) * (lam0 * (M : ℚ))) := by ring
          _ = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + (t : ℚ) * (step.num : ℚ) := by rw [hstep_q]
          _ = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + ((t : ℤ) * step.num : ℚ) := by push_cast; ring
      have hR := congrArg (fun u : ℚ => (u : ℝ)) hkQ
      push_cast at hR ⊢
      exact hR
    rw [hshift] at hlo hhi
    push_cast at hlo hhi
    have hloQ : lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L ≤ (x1' : ℚ) := by
      have hloR : ((lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L : ℚ) : ℝ) ≤ ((x1' : ℚ) : ℝ) := by
        push_cast [x1']; linarith
      exact_mod_cast hloR
    have hhiQ : (x1' : ℚ) ≤ lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U := by
      have hhiR : ((x1' : ℚ) : ℝ) ≤ ((lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U : ℚ) : ℝ) := by
        push_cast [x1']; linarith
      exact_mod_cast hhiR
    have hceil_le : ⌈lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L⌉ ≤ x1' := Int.ceil_le.mpr hloQ
    have hle_floor : x1' ≤ ⌊lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U⌋ := Int.le_floor.mpr hhiQ
    have hlt := hclean ⟨r, hr_lt⟩
    dsimp only at hlt
    omega
  · intro hall k
    by_contra hnot
    push Not at hnot
    let x1 : ℤ := ⌈lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L⌉
    have hloQ : lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L ≤ (x1 : ℚ) := Int.le_ceil _
    have hhiQ : (x1 : ℚ) ≤ lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U := by
      have h1 : (x1 : ℚ) ≤ (⌊lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U⌋ : ℚ) := by
        dsimp only [x1]; exact_mod_cast hnot
      exact le_trans h1 (Int.floor_le _)
    apply hall k.val x1
    constructor
    · have hR : ((lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L : ℚ) : ℝ) ≤ ((x1 : ℚ) : ℝ) := by
        exact_mod_cast hloQ
      push_cast at hR; exact hR
    · have hR : ((x1 : ℚ) : ℝ) ≤ ((lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U : ℚ) : ℝ) := by
        exact_mod_cast hhiQ
      push_cast at hR; exact hR

/-- Theorem 7 (Exact Finite-Time Decidability Equivalence for Constant-Slope Rays):
    Given constant-slope exact rational fiber specs over every projection point z'' in Z
    (with rayPt(k) not in X for all k), the infinite quantifier
       forall k : N, IsObserver X (rayPt a0 M c k)
    holds IF AND ONLY IF the finite decidable predicate holds across all z'' in Z! -/
theorem constant_slope_ray_iff {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X)
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
    (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z'')
    (h_c_clean : ∀ (hc : c ∈ Z),
      (specs c hc).lam0 = 1 → (specs c hc).L = 0 ∧ (specs c hc).U = 0) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
      (∀ z'' (hz : z'' ∈ Z),
        if (specs z'' hz).lam0 = 0 then
          FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
        else if z'' = c then
          (specs z'' hz).lam0 = 1
        else
          MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U) := by
  constructor
  · intro hall z'' hz
    let sp := specs z'' hz
    by_cases hlam0 : sp.lam0 = 0
    · simp only [sp, hlam0, ite_true]
      intro x1 hx1
      have hloQ : sp.L ≤ (x1 : ℚ) := le_trans (Int.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hx1).1)
      have hhiQ : (x1 : ℚ) ≤ sp.U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hx1).2) (Int.floor_le _)
      -- Show consI x1 z'' in conv(X union {rayPt 0}) with w0 = 0.
      rcases sp.hL_attained with ⟨wtL, hwtL_in, hwtL_eq⟩
      rcases sp.hU_attained with ⟨wtU, hwtU_in, hwtU_eq⟩
      have hLU_le : sp.L ≤ sp.U := le_trans hloQ hhiQ
      -- Convex combination of wtL and wtU achieves head coordinate x1 and w0 = 0.
      have hconv : InConvHull ((insert (rayPt a0 M c 0) X).image coePt) (coePt (consI x1 z'')) := by
        rw [inConvHull_insert_iff X (rayPt a0 M c 0) (hray_not_X 0)]
        by_cases hLU_eq : sp.L = sp.U
        · have hx1_eq : (x1 : ℝ) = (sp.L : ℝ) := by
            have : (x1 : ℚ) = sp.L := le_antisymm (hLU_eq ▸ hhiQ) hloQ
            exact_mod_cast this
          refine ⟨0, wtL, le_refl 0, hwtL_in.2.1, ?_, fun idx => ?_⟩
          · have := hwtL_in.2.2.1; rw [hlam0, Rat.cast_zero] at this; exact this
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change 0 * _ + ∑ x ∈ X, wtL x * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [zero_mul, zero_add, hwtL_eq, headI_consI, hx1_eq]
            · change 0 * _ + ∑ x ∈ X, wtL x * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [zero_mul, zero_add, tailI_consI]
              have := hwtL_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at this; exact this
        · have hUL_pos : (0 : ℝ) < (sp.U : ℝ) - (sp.L : ℝ) := by
            have : sp.L < sp.U := lt_of_le_of_ne hLU_le hLU_eq
            have : (sp.L : ℝ) < (sp.U : ℝ) := by exact_mod_cast this
            linarith
          let θ : ℝ := ((x1 : ℝ) - (sp.L : ℝ)) / ((sp.U : ℝ) - (sp.L : ℝ))
          have hloR : (sp.L : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hloQ
          have hhiR : (x1 : ℝ) ≤ (sp.U : ℝ) := by exact_mod_cast hhiQ
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hloR) (le_of_lt hUL_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
          refine ⟨0, fun x => (1 - θ) * wtL x + θ * wtU x, le_refl 0, ?_, ?_, fun idx => ?_⟩
          · intro x hx; exact add_nonneg (mul_nonneg (by linarith) (hwtL_in.2.1 x hx))
              (mul_nonneg hθ0 (hwtU_in.2.1 x hx))
          · simp only [zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 := hwtL_in.2.2.1; rw [hlam0, Rat.cast_zero, zero_add] at h1
            have h2 := hwtU_in.2.2.1; rw [hlam0, Rat.cast_zero, zero_add] at h2
            rw [h1, h2]; ring
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change 0 * _ + ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [zero_mul, zero_add, headI_consI]
              have hs : ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                  (1 - θ) * (sp.L : ℝ) + θ * (sp.U : ℝ) := by
                have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                    (1 - θ) * (wtL x * (headI x : ℝ)) + θ * (wtU x * (headI x : ℝ)) := by
                  intro x _; ring
                rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                    hwtL_eq, hwtU_eq]
              rw [hs]; dsimp only [θ]; field_simp [ne_of_gt hUL_pos]; ring
            · change 0 * _ + ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [zero_mul, zero_add, tailI_consI]
              have h1 := hwtL_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at h1
              have h2 := hwtU_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at h2
              have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) =
                  (1 - θ) * (wtL x * (tailI x j : ℝ)) + θ * (wtU x * (tailI x j : ℝ)) := by
                intro x _; ring
              rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
              ring
      have hmem := (hall 0).2 (consI x1 z'') hconv
      rcases Finset.mem_insert.mp hmem with heq | hinX
      · -- Could consI x1 z'' = rayPt 0? Impossible because then z'' = c, so (w0=1, wt=0) in Lambda(c), forcing lam0 = 1 != 0!
        have hzc : z'' = c := by
          have := congrArg tailI heq; simpa [rayPt, tailI_consI] using this
        have h1 : (1 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 1 (fun _ => 0) ⟨by norm_num, fun _ _ => le_refl 0, by simp, fun j => by simp [hzc]⟩
        rw [hlam0, Rat.cast_zero] at h1; norm_num at h1
      · exact hinX
    · simp only [sp, hlam0, ite_false]
      by_cases hzc : z'' = c
      · simp only [hzc, ite_true]
        have h1 : (1 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 1 (fun _ => 0) ⟨by norm_num, fun _ _ => le_refl 0, by simp, fun j => by simp [hzc]⟩
        exact_mod_cast h1.symm
      · simp only [hzc, ite_false]
        rw [movingFiberClean_iff_forall_nat]
        intro k x1 ⟨hlo, hhi⟩
        rcases sp.hL_attained with ⟨wtL, hwtL_in, hwtL_eq⟩
        rcases sp.hU_attained with ⟨wtU, hwtU_in, hwtU_eq⟩
        let ak : ℝ := (a0 : ℝ) + (k : ℝ) * (M : ℝ)
        have hLU_le : (sp.L : ℝ) ≤ (sp.U : ℝ) := by linarith
        have hconv : InConvHull ((insert (rayPt a0 M c k) X).image coePt) (coePt (consI x1 z'')) := by
          rw [inConvHull_insert_iff X (rayPt a0 M c k) (hray_not_X k)]
          by_cases hLU_eq : (sp.L : ℝ) = (sp.U : ℝ)
          · have hx1_eq : (x1 : ℝ) = (sp.lam0 : ℝ) * ak + (sp.L : ℝ) := by linarith
            refine ⟨(sp.lam0 : ℝ), wtL, hwtL_in.1, hwtL_in.2.1, hwtL_in.2.2.1, fun idx => ?_⟩
            refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) + ∑ x ∈ X, wtL x * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [rayPt, headI_consI, headI_consI, hwtL_eq]; push_cast; linarith
            · change (sp.lam0 : ℝ) * (tailI (rayPt a0 M c k) j : ℝ) + ∑ x ∈ X, wtL x * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [rayPt, tailI_consI, tailI_consI]; exact hwtL_in.2.2.2 j
          · have hUL_pos : 0 < (sp.U : ℝ) - (sp.L : ℝ) := lt_of_le_of_ne hLU_le hLU_eq |> sub_pos.mpr
            let θ : ℝ := ((x1 : ℝ) - ((sp.lam0 : ℝ) * ak + (sp.L : ℝ))) / ((sp.U : ℝ) - (sp.L : ℝ))
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hUL_pos)
            have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
            refine ⟨(sp.lam0 : ℝ), fun x => (1 - θ) * wtL x + θ * wtU x, hwtL_in.1, ?_, ?_, fun idx => ?_⟩
            · intro x hx; exact add_nonneg (mul_nonneg (by linarith) (hwtL_in.2.1 x hx))
                (mul_nonneg hθ0 (hwtU_in.2.1 x hx))
            · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              have s1 := hwtL_in.2.2.1; have s2 := hwtU_in.2.2.1
              nlinarith
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
              · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
                change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) +
                  ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
                rw [rayPt, headI_consI, headI_consI]
                have hs : ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                    (1 - θ) * (sp.L : ℝ) + θ * (sp.U : ℝ) := by
                  have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                      (1 - θ) * (wtL x * (headI x : ℝ)) + θ * (wtU x * (headI x : ℝ)) := by intro x _; ring
                  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                      hwtL_eq, hwtU_eq]
                rw [hs]; push_cast; dsimp only [θ, ak]; field_simp [ne_of_gt hUL_pos]; ring
              · change (sp.lam0 : ℝ) * (tailI (rayPt a0 M c k) j : ℝ) +
                  ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
                rw [rayPt, tailI_consI, tailI_consI]
                have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) =
                    (1 - θ) * (wtL x * (tailI x j : ℝ)) + θ * (wtU x * (tailI x j : ℝ)) := by intro x _; ring
                rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                have s1 := hwtL_in.2.2.2 j; have s2 := hwtU_in.2.2.2 j
                nlinarith
        have hmem := (hall k).2 (consI x1 z'') hconv
        rcases Finset.mem_insert.mp hmem with heq | hinX
        · exact hzc (by have := congrArg tailI heq; simpa [rayPt, tailI_consI] using this)
        · -- consI x1 z'' in X forces w0 = 0 in Lambda(z''), contradicting lam0 != 0!
          classical
          let wt0 : IntPt (1 + m) → ℝ := fun x => if x = consI x1 z'' then 1 else 0
          have h0 : (0 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 0 wt0 ⟨le_refl 0, fun x _ => by dsimp [wt0]; split_ifs <;> norm_num, by simp [wt0, hinX], fun j => by
            rw [zero_mul, zero_add]
            have : ∀ x ∈ X, wt0 x * (tailI x j : ℝ) = if x = consI x1 z'' then (tailI x j : ℝ) else 0 := by intro x _; dsimp [wt0]; split_ifs <;> ring
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hinX, tailI_consI]⟩
          exact hlam0 (by exact_mod_cast h0.symm)
  · intro hcond k
    refine ⟨hray_not_X k, fun z hz => ?_⟩
    rcases (inConvHull_insert_iff X (rayPt a0 M c k) (hray_not_X k) (coePt z)).mp hz with
      ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
    let x1 : ℤ := headI z
    let z'' : IntPt m := tailI z
    have hwp : InWeightPoly X c z'' w0 wt := ⟨hw0, hwt, hsum, fun j => by
      have hj := hcoord (Fin.natAdd 1 j)
      simpa [rayPt, tailI, consI, coePt, z''] using hj⟩
    have hzZ : z'' ∈ Z := hZ_cover z'' w0 wt hwp
    let sp := specs z'' hzZ
    have hw0_eq : w0 = (sp.lam0 : ℝ) := sp.hlam_const w0 wt hwp
    have hLU := sp.hLU_bound w0 wt hwp
    have hx1_eq : (sp.lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + ∑ x ∈ X, wt x * (headI x : ℝ) = (x1 : ℝ) := by
      have h0 := hcoord (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩)
      rw [hw0_eq] at h0
      change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) + ∑ x ∈ X, wt x * (headI x : ℝ) = (headI z : ℝ) at h0
      rw [rayPt, headI_consI] at h0
      push_cast at h0
      exact h0
    have hcz := hcond z'' hzZ
    by_cases hlam0 : sp.lam0 = 0
    · simp only [sp, hlam0, ite_true] at hcz
      rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at hx1_eq
      have hloQ : sp.L ≤ (x1 : ℚ) := by exact_mod_cast (hx1_eq ▸ hLU.1)
      have hhiQ : (x1 : ℚ) ≤ sp.U := by exact_mod_cast (hx1_eq ▸ hLU.2)
      have hmemX : consI x1 z'' ∈ X := hcz x1 (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hloQ, Int.le_floor.mpr hhiQ⟩)
      rw [← consI_head_tail z]
      exact Finset.mem_insert_of_mem hmemX
    · simp only [sp, hlam0, ite_false] at hcz
      by_cases hzc : z'' = c
      · simp only [hzc, ite_true] at hcz
        have hLU0 : sp.L = 0 ∧ sp.U = 0 := by
          dsimp only [sp]; subst hzc; exact h_c_clean hzZ hcz
        have hL0 : sp.L = 0 := hLU0.1
        have hU0 : sp.U = 0 := hLU0.2
        have hsum0 : ∑ x ∈ X, wt x * (headI x : ℝ) = 0 := by
          rw [hL0, Rat.cast_zero] at hLU; rw [hU0, Rat.cast_zero] at hLU; linarith
        rw [hcz, Rat.cast_one, one_mul, hsum0, add_zero] at hx1_eq
        have hx1_val : x1 = a0 + (k : ℤ) * (M : ℤ) := by exact_mod_cast hx1_eq.symm
        have hz_eq : z = rayPt a0 M c k := by
          rw [← consI_head_tail z]
          change consI x1 z'' = consI (a0 + (k : ℤ) * (M : ℤ)) c
          rw [hx1_val, hzc]
        rw [hz_eq]; exact Finset.mem_insert_self _ _
      · simp only [hzc, ite_false] at hcz
        have hno := (movingFiberClean_iff_forall_nat a0 M sp.lam0 sp.L sp.U).mp hcz k x1
        exfalso
        exact hno ⟨by linarith, by linarith⟩

/-! ### Concrete 4D Width-2 Verification: 2 * Delta_4 has Infinite Observers via Arithmetic Line (k, 1, 1, 1) -/

/-- The 4-dimensional lattice-convex set 2 * Delta_4 = { x in Z^4_{>= 0} : sum x_i <= 2 }
    (15 lattice points, lattice width 2 = w^infty(4)). -/
def isTwoDelta4 (x : IntPt 4) : Bool :=
  (0 ≤ x 0) && (0 ≤ x 1) && (0 ≤ x 2) && (0 ≤ x 3) && (x 0 + x 1 + x 2 + x 3 ≤ 2)

/-- Membership characterization for 2 * Delta_4. -/
def twoDelta4Box : Finset (IntPt 4) :=
  (Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2).image
    (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2])

def twoDelta4 : Finset (IntPt 4) :=
  twoDelta4Box.filter (fun x => isTwoDelta4 x)

lemma mem_twoDelta4_iff (x : IntPt 4) :
    x ∈ twoDelta4 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 + x 2 + x 3 ≤ 2 := by
  unfold twoDelta4 twoDelta4Box isTwoDelta4
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hsum⟩⟩
    exact ⟨h0, h1, h2, h3, hsum⟩
  · rintro ⟨h0, h1, h2, h3, hsum⟩
    refine ⟨⟨(x 0, x 1, x 2, x 3), ?_, ?_⟩, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hsum⟩⟩
    · dsimp only
      exact ⟨⟨h0, by omega⟩, ⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩
    · funext i
      fin_cases i <;> rfl

/-- 2 * Delta_4 is lattice-convex in Z^4. -/
theorem twoDelta4_latticeConvex : IsLatticeConvex twoDelta4 := by
  intro z hz
  rcases hz with ⟨w, hw0, hw1, hwc⟩
  have hcoord_nonneg : ∀ i : Fin 4, 0 ≤ z i := by
    intro i
    have hR : (0 : ℝ) ≤ (z i : ℝ) := by
      have hi := hwc i; dsimp only [coePt] at hi
      rw [← hi]
      apply Finset.sum_nonneg
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rcases (mem_twoDelta4_iff x).mp hx with ⟨h0, h1, h2, h3, _⟩
      have hxi : (0 : ℝ) ≤ (x i : ℝ) := by
        fin_cases i
        · exact_mod_cast h0
        · exact_mod_cast h1
        · exact_mod_cast h2
        · exact_mod_cast h3
      exact mul_nonneg (hw0 _ hp) hxi
    exact_mod_cast hR
  have hsum_le : z 0 + z 1 + z 2 + z 3 ≤ 2 := by
    have hR : (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) ≤ 2 := by
      have hc0 := hwc 0; have hc1 := hwc 1; have hc2 := hwc 2; have hc3 := hwc 3
      dsimp only [coePt] at hc0 hc1 hc2 hc3
      rw [← hc0, ← hc1, ← hc2, ← hc3]
      calc
        ∑ p ∈ twoDelta4.image coePt, w p * p 0 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 1 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 2 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 3
          = ∑ p ∈ twoDelta4.image coePt, w p * (p 0 + p 1 + p 2 + p 3) := by
              simp only [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ ∑ p ∈ twoDelta4.image coePt, w p * 2 := by
              apply Finset.sum_le_sum; intro p hp
              rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
              have hx4 := (mem_twoDelta4_iff x).mp hx
              have hle2 : (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ) ≤ 2 := by exact_mod_cast hx4.2.2.2.2
              exact mul_le_mul_of_nonneg_left hle2 (hw0 _ hp)
        _ = (∑ p ∈ twoDelta4.image coePt, w p) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 := by rw [hw1, one_mul]
    exact_mod_cast hR
  exact (mem_twoDelta4_iff z).mpr ⟨hcoord_nonneg 0, hcoord_nonneg 1, hcoord_nonneg 2, hcoord_nonneg 3, hsum_le⟩

/-- Theorem 8 (Concrete 4D Width-2 Arithmetic Line):
    Every point (k, 1, 1, 1) (k in Z) is an observer of the 4D width-2 polytope 2 * Delta_4.
    Hence Obs(2 * Delta_4) contains a bi-infinite arithmetic line and is infinite. -/
theorem twoDelta4_arith_line : HasArithLine (ObsSet twoDelta4) := by
  refine ⟨![0, 1, 1, 1], ![1, 0, 0, 0], ?_, fun k => ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · let yk : IntPt 4 := linePt ![0, 1, 1, 1] ![1, 0, 0, 0] k
    have hyk_not : yk ∉ twoDelta4 := by
      intro hmem
      have h := (mem_twoDelta4_iff yk).mp hmem
      have h1 : yk 1 = 1 := by simp [yk, linePt]
      have h2 : yk 2 = 1 := by simp [yk, linePt]
      have h3 : yk 3 = 1 := by simp [yk, linePt]
      omega
    refine ⟨hyk_not, fun z hz => ?_⟩
    rcases (inConvHull_insert_iff twoDelta4 yk hyk_not (coePt z)).mp hz with
      ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
    by_cases hw0_zero : w0 = 0
    · -- w0 = 0 => z in conv(twoDelta4) cap Z^4 = twoDelta4
      have hz_in : InConvHull (twoDelta4.image coePt) (coePt z) := by
        classical
        let W : RealPt 4 → ℝ := fun p =>
          if h : ∃ x ∈ twoDelta4, coePt x = p then wt (Classical.choose h) else 0
        have hW : ∀ x ∈ twoDelta4, W (coePt x) = wt x := by
          intro x hx
          have hex : ∃ a ∈ twoDelta4, coePt a = coePt x := ⟨x, hx, rfl⟩
          have hch : Classical.choose hex = x := coePt_injective (Classical.choose_spec hex).2
          simp [W, hex, hch]
        refine ⟨W, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          rw [hW x hx]; exact hwt x hx
        · rw [Finset.sum_image (fun a _ b _ h => coePt_injective h),
              Finset.sum_congr rfl (fun x hx => hW x hx)]
          linarith
        · intro i
          rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)]
          have hc : ∑ x ∈ twoDelta4, W (coePt x) * coePt x i = ∑ x ∈ twoDelta4, wt x * (x i : ℝ) := by
            apply Finset.sum_congr rfl; intro x hx; rw [hW x hx]; rfl
          rw [hc]
          have hi := hcoord i
          rw [hw0_zero, zero_mul, zero_add] at hi
          exact hi
      exact Finset.mem_insert_of_mem (twoDelta4_latticeConvex z hz_in)
    · -- w0 > 0 => z_1, z_2, z_3 >= w0 > 0 => integers z_1, z_2, z_3 >= 1 => z_1+z_2+z_3 >= 3 => w0 = 1 => z = yk.
      have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 (Ne.symm hw0_zero)
      have hz_ge1 : ∀ i : Fin 4, i ≠ 0 → (1 : ℤ) ≤ z i := by
        intro i hi0
        have hyki : (yk i : ℝ) = 1 := by
          fin_cases i
          · exact absurd rfl hi0
          · simp [yk, linePt]
          · simp [yk, linePt]
          · simp [yk, linePt]
        have hsum_nn : 0 ≤ ∑ x ∈ twoDelta4, wt x * (x i : ℝ) := by
          apply Finset.sum_nonneg; intro x hx
          rcases (mem_twoDelta4_iff x).mp hx with ⟨h0, h1, h2, h3, _⟩
          have hxi : (0 : ℝ) ≤ (x i : ℝ) := by
            fin_cases i
            · exact_mod_cast h0
            · exact_mod_cast h1
            · exact_mod_cast h2
            · exact_mod_cast h3
          exact mul_nonneg (hwt x hx) hxi
        have hzi_pos : (0 : ℝ) < (z i : ℝ) := by
          have hi := hcoord i; dsimp only [coePt] at hi; rw [hyki, mul_one] at hi; linarith
        have hzi_int : (0 : ℤ) < z i := by exact_mod_cast hzi_pos
        omega
      have hz123_ge3 : (3 : ℝ) ≤ (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) := by
        have h1 : (1 : ℤ) ≤ z 1 := hz_ge1 1 (by decide)
        have h2 : (1 : ℤ) ≤ z 2 := hz_ge1 2 (by decide)
        have h3 : (1 : ℤ) ≤ z 3 := hz_ge1 3 (by decide)
        exact_mod_cast (by omega : (3 : ℤ) ≤ z 1 + z 2 + z 3)
      have hz123_le : (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) ≤ 3 * w0 + 2 * (1 - w0) := by
        have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
        dsimp only [coePt] at h1 h2 h3
        have hy1 : (yk 1 : ℝ) = 1 := by simp [yk, linePt]
        have hy2 : (yk 2 : ℝ) = 1 := by simp [yk, linePt]
        have hy3 : (yk 3 : ℝ) = 1 := by simp [yk, linePt]
        rw [hy1, mul_one] at h1; rw [hy2, mul_one] at h2; rw [hy3, mul_one] at h3
        have hsum_le2 : ∑ x ∈ twoDelta4, wt x * ((x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ)) ≤
            2 * (∑ x ∈ twoDelta4, wt x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro x hx
          have hx4 := (mem_twoDelta4_iff x).mp hx
          have hle : (x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ) ≤ 2 := by
            exact_mod_cast (by omega : x 1 + x 2 + x 3 ≤ 2)
          have hnn := hwt x hx
          nlinarith
        have hcomb : ∑ x ∈ twoDelta4, wt x * (x 1 : ℝ) + ∑ x ∈ twoDelta4, wt x * (x 2 : ℝ) +
            ∑ x ∈ twoDelta4, wt x * (x 3 : ℝ) =
            ∑ x ∈ twoDelta4, wt x * ((x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ)) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _; ring
        linarith
      have hw0_1 : w0 = 1 := by
        have hwt_sum_nn : 0 ≤ ∑ x ∈ twoDelta4, wt x := Finset.sum_nonneg (fun x hx => hwt x hx)
        linarith
      have hwt_zero : ∀ x ∈ twoDelta4, wt x = 0 := by
        have hsum0 : ∑ x ∈ twoDelta4, wt x = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => hwt x hx)).mp hsum0
      have hz_eq : z = yk := by
        funext i
        have hi := hcoord i; dsimp only [coePt] at hi
        have h0 : ∑ x ∈ twoDelta4, wt x * (x i : ℝ) = 0 :=
          Finset.sum_eq_zero (fun x hx => by rw [hwt_zero x hx, zero_mul])
        rw [hw0_1, one_mul, h0, add_zero] at hi
        exact_mod_cast hi.symm
      rw [hz_eq]
      exact Finset.mem_insert_self _ _

theorem twoDelta4_infinite_obs : (ObsSet twoDelta4).Infinite :=
  hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay twoDelta4_arith_line)

end AHSQ22
