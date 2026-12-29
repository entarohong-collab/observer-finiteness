module

public import AHS_Q22_Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Rat.Floor

@[expose] public section


namespace AHSQ22

open scoped BigOperators

/-! ### 1. Multi-Point Flatness Lemma (All Dimensions r >= 1) -/

/-- Open-ball interior membership in the convex hull of a finite set S subset R^r. -/
def InOpenConv {r : ℕ} (S : Finset (RealPt r)) (z : RealPt r) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : RealPt r, (∀ i : Fin r, |y i - z i| < ε) → InConvHull S y

/-- Lattice width of conv(S) in integer direction u. -/
def polyWidth {r : ℕ} (S : Finset (RealPt r)) (hS : S.Nonempty) (u : IntPt r) : ℝ :=
  S.sup' hS (dotIR u) - S.inf' hS (dotIR u)

/-- Khinchin's Flatness Property in dimension r with constant F >= 0:
    every nonempty finite vertex set S subset R^r whose convex hull has no interior
    integer point admits a nonzero integer direction u with width <= F. -/
def KhinchinFlatness (r : ℕ) (F : ℝ) : Prop :=
  0 ≤ F ∧ ∀ (S : Finset (RealPt r)) (hS : S.Nonempty),
    (∀ z : IntPt r, ¬ InOpenConv S (coePt z)) →
    ∃ u : IntPt r, u ≠ 0 ∧ polyWidth S hS u ≤ F

lemma inConvHull_of_inOpenConv {r : ℕ} {S : Finset (RealPt r)} {z : RealPt r}
    (h : InOpenConv S z) : InConvHull S z := by
  rcases h with ⟨ε, hε, hball⟩
  exact hball z (fun i => by simp [hε])

lemma dotIR_inConvHull_bounds {r : ℕ} {S : Finset (RealPt r)} (hS : S.Nonempty)
    {z : RealPt r} (hz : InConvHull S z) (u : IntPt r) :
    S.inf' hS (dotIR u) ≤ dotIR u z ∧ dotIR u z ≤ S.sup' hS (dotIR u) := by
  rcases hz with ⟨w, hw0, hw1, hwc⟩
  have hdot : dotIR u z = ∑ x ∈ S, w x * dotIR u x := by
    unfold dotIR
    calc
      ∑ i : Fin r, (u i : ℝ) * z i
        = ∑ i : Fin r, (u i : ℝ) * ∑ x ∈ S, w x * x i := by
            apply Finset.sum_congr rfl; intro i _; rw [hwc i]
      _ = ∑ i : Fin r, ∑ x ∈ S, w x * ((u i : ℝ) * x i) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x ∈ S, ∑ i : Fin r, w x * ((u i : ℝ) * x i) := Finset.sum_comm
      _ = ∑ x ∈ S, w x * ∑ i : Fin r, (u i : ℝ) * x i := by
            apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
  rw [hdot]
  constructor
  · calc
      S.inf' hS (dotIR u) = (∑ x ∈ S, w x) * S.inf' hS (dotIR u) := by rw [hw1, one_mul]
      _ = ∑ x ∈ S, w x * S.inf' hS (dotIR u) := Finset.sum_mul S w _
      _ ≤ ∑ x ∈ S, w x * dotIR u x := by
            apply Finset.sum_le_sum; intro x hx
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le (dotIR u) hx) (hw0 x hx)
  · calc
      ∑ x ∈ S, w x * dotIR u x
        ≤ ∑ x ∈ S, w x * S.sup' hS (dotIR u) := by
            apply Finset.sum_le_sum; intro x hx
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (dotIR u) hx) (hw0 x hx)
      _ = (∑ x ∈ S, w x) * S.sup' hS (dotIR u) := (Finset.sum_mul S w _).symm
      _ = S.sup' hS (dotIR u) := by rw [hw1, one_mul]

lemma coord_strict_of_inOpenConv {r : ℕ} {S : Finset (RealPt r)} (hS : S.Nonempty)
    {z : RealPt r} (hz : InOpenConv S z) (i0 : Fin r) :
    S.inf' hS (fun x => x i0) < z i0 ∧ z i0 < S.sup' hS (fun x => x i0) := by
  rcases hz with ⟨ε, hε, hball⟩
  let u0 : IntPt r := fun i => if i = i0 then 1 else 0
  have hu0 : ∀ x : RealPt r, dotIR u0 x = x i0 := by
    intro x; unfold dotIR u0; simp
  have h1 : InConvHull S (fun i => if i = i0 then z i - ε / 2 else z i) := by
    apply hball; intro i; split_ifs <;> simp [abs_of_pos, hε]
  have h2 : InConvHull S (fun i => if i = i0 then z i + ε / 2 else z i) := by
    apply hball; intro i; split_ifs <;> simp [abs_of_pos, hε]
  have hb1 := (dotIR_inConvHull_bounds hS h1 u0).1
  have hb2 := (dotIR_inConvHull_bounds hS h2 u0).2
  have hinf : S.inf' hS (dotIR u0) = S.inf' hS (fun x => x i0) :=
    Finset.inf'_congr hS rfl (fun x _ => hu0 x)
  have hsup : S.sup' hS (dotIR u0) = S.sup' hS (fun x => x i0) :=
    Finset.sup'_congr hS rfl (fun x _ => hu0 x)
  rw [hinf, hu0] at hb1; simp only [ite_true] at hb1
  rw [hsup, hu0] at hb2; simp only [ite_true] at hb2
  constructor <;> linarith

lemma inConvHull_convex_comb3 {r : ℕ} {S : Finset (RealPt r)}
    {a b x : RealPt r} (ha : a ∈ S) (hb : b ∈ S) (hx : InConvHull S x)
    {t1 t2 t3 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht : t1 + t2 + t3 = 1) :
    InConvHull S (fun i => t1 * a i + t2 * b i + t3 * x i) := by
  classical
  rcases hx with ⟨w, hw0, hw1, hwc⟩
  let W : RealPt r → ℝ := fun p =>
    (if p = a then t1 else 0) + (if p = b then t2 else 0) + t3 * w p
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    have h1 : 0 ≤ (if p = a then t1 else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if p = b then t2 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ t3 * w p := mul_nonneg ht3 (hw0 p hp)
    linarith
  · simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one,
      Finset.sum_ite_eq', ha, hb, ite_true]
    exact ht
  · intro i
    have hsum : ∑ p ∈ S, W p * p i =
        (∑ p ∈ S, (if p = a then t1 else 0) * p i) +
        (∑ p ∈ S, (if p = b then t2 else 0) * p i) +
        t3 * (∑ p ∈ S, w p * p i) := by
      simp only [W, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hsum, hwc i]
    have ha_sum : ∑ p ∈ S, (if p = a then t1 else 0) * p i = t1 * a i := by
      have : ∀ p ∈ S, (if p = a then t1 else 0) * p i = if p = a then t1 * p i else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [ha]
    have hb_sum : ∑ p ∈ S, (if p = b then t2 else 0) * p i = t2 * b i := by
      have : ∀ p ∈ S, (if p = b then t2 else 0) * p i = if p = b then t2 * p i else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hb]
    rw [ha_sum, hb_sum]

/-- Theorem 1 (Multi-Point Flatness Lemma):
    If conv(S) in R^r (r >= 1) contains at most N interior lattice points,
    then its lattice width is at most (N + 1) * F. -/
theorem multi_point_flatness {r : ℕ} (hr : 0 < r) {F : ℝ}
    (hF : KhinchinFlatness r F) {N : ℕ}
    (S : Finset (RealPt r)) (hS : S.Nonempty)
    (E : Finset (IntPt r)) (hE_card : E.card ≤ N)
    (hE_cover : ∀ z : IntPt r, InOpenConv S (coePt z) → z ∈ E) :
    ∃ u : IntPt r, u ≠ 0 ∧ polyWidth S hS u ≤ ((N : ℝ) + 1) * F := by
  classical
  -- If conv(S) has empty interior, it is already lattice-free.
  by_cases hInt : ∃ z0 : RealPt r, InOpenConv S z0
  · rcases hInt with ⟨z0, hz0⟩
    let i0 : Fin r := ⟨0, hr⟩
    have hstrict := coord_strict_of_inOpenConv hS hz0 i0
    let α : ℝ := S.inf' hS (fun x => x i0)
    let β : ℝ := S.sup' hS (fun x => x i0)
    have hαβ : α < β := lt_trans hstrict.1 hstrict.2
    rcases Finset.exists_mem_eq_inf' hS (fun x => x i0) with ⟨a, haS, ha_eq⟩
    rcases Finset.exists_mem_eq_sup' hS (fun x => x i0) with ⟨b, hbS, hb_eq⟩
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let f_m : Fin (N + 1) → RealPt r → RealPt r := fun m x i =>
      (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i +
      ((m.val : ℝ) / ((N : ℝ) + 1)) * b i +
      (1 / ((N : ℝ) + 1)) * x i
    let Sm : Fin (N + 1) → Finset (RealPt r) := fun m => S.image (f_m m)
    have hSm_ne : ∀ m, (Sm m).Nonempty := fun m => hS.image (f_m m)
    -- Every interior point of conv(Sm m) lies in InOpenConv S and in the m-th open slice.
    have hSm_sub : ∀ m (y : RealPt r), InOpenConv (Sm m) y →
        InOpenConv S y ∧
        α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) < y i0 ∧
        y i0 < α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
      intro m y hy
      have htsum : (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) +
          ((m.val : ℝ) / ((N : ℝ) + 1)) + (1 / ((N : ℝ) + 1)) = 1 := by
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        rw [hcast]
        field_simp [ne_of_gt hN1_pos]
        ring
      have hconv_lift : ∀ z : RealPt r, InConvHull (Sm m) z → InConvHull S z := by
        intro z hz
        rcases hz with ⟨w, hw0, hw1, hwc⟩
        -- Pull back weights to S: z = t1 * a + t2 * b + t3 * x_avg
        let W : RealPt r → ℝ := fun p => ∑ q ∈ Sm m, if f_m m p = q then w q else 0
        -- Injectivity makes this pullback unambiguous.
        have hfm_inj : Function.Injective (f_m m) := by
          intro x1 x2 hfx
          funext i
          have hi := congrFun hfx i
          simp only [f_m] at hi
          have hmul : (1 / ((N : ℝ) + 1)) * x1 i = (1 / ((N : ℝ) + 1)) * x2 i := by linarith
          exact mul_left_cancel₀ (one_div_ne_zero (ne_of_gt hN1_pos)) hmul
        have hsum_img : ∑ p ∈ S, w (f_m m p) = 1 := by
          rw [← Finset.sum_image (fun x _ y _ h => hfm_inj h)]; exact hw1
        have hx_in : InConvHull S (fun i => ∑ p ∈ S, w (f_m m p) * p i) := by
          refine ⟨fun p => w (f_m m p), ?_, hsum_img, fun _ => rfl⟩
          intro p hp; exact hw0 _ (Finset.mem_image_of_mem (f_m m) hp)
        have hz_eq : z = fun i =>
            (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * b i +
            (1 / ((N : ℝ) + 1)) * (∑ p ∈ S, w (f_m m p) * p i) := by
          funext i
          have hi := (hwc i).symm
          rw [Finset.sum_image (fun x _ y _ h => hfm_inj h)] at hi
          rw [hi]
          simp only [f_m, mul_add, Finset.sum_add_distrib]
          have s1 : ∑ p ∈ S, w (f_m m p) * ((((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i) =
              (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i := by
            rw [← Finset.sum_mul, hsum_img, one_mul]
          have s2 : ∑ p ∈ S, w (f_m m p) * (((m.val : ℝ) / ((N : ℝ) + 1)) * b i) =
              ((m.val : ℝ) / ((N : ℝ) + 1)) * b i := by
            rw [← Finset.sum_mul, hsum_img, one_mul]
          have s3 : ∑ p ∈ S, w (f_m m p) * ((1 / ((N : ℝ) + 1)) * p i) =
              (1 / ((N : ℝ) + 1)) * ∑ p ∈ S, w (f_m m p) * p i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          rw [s1, s2, s3]
        rw [hz_eq]
        exact inConvHull_convex_comb3 haS hbS hx_in (by positivity) (by positivity) (by positivity) htsum
      have hyS : InOpenConv S y := by
        rcases hy with ⟨ε, hε, hball⟩
        exact ⟨ε, hε, fun z hz => hconv_lift z (hball z hz)⟩
      have hslice := coord_strict_of_inOpenConv (hSm_ne m) hy i0
      have hinf_m : α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) ≤ (Sm m).inf' (hSm_ne m) (fun x => x i0) := by
        rw [Finset.le_inf'_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        have hxα : α ≤ x i0 := Finset.inf'_le (fun p => p i0) hxS
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        simp only [f_m, ← ha_eq, ← hb_eq, hcast]
        have hle : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * α ≤
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * x i0 := by
          gcongr
        have hid : α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) =
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * α := by
          field_simp [ne_of_gt hN1_pos]; ring
        linarith
      have hsup_m : (Sm m).sup' (hSm_ne m) (fun x => x i0) ≤ α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
        rw [Finset.sup'_le_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        have hxβ : x i0 ≤ β := Finset.le_sup' (fun p => p i0) hxS
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        simp only [f_m, ← ha_eq, ← hb_eq, hcast]
        have hle : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * x i0 ≤
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * β := by
          gcongr
        have hid : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * β =
            α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
          field_simp [ne_of_gt hN1_pos]; ring
        linarith
      exact ⟨hyS, lt_of_le_of_lt hinf_m hslice.1, lt_of_lt_of_le hslice.2 hsup_m⟩
    -- By pigeonhole, some Sm m has no interior integer point.
    have hex_empty : ∃ m : Fin (N + 1), ∀ z : IntPt r, ¬ InOpenConv (Sm m) (coePt z) := by
      by_contra hnone
      push Not at hnone
      choose g hg using hnone
      have hgE : ∀ m : Fin (N + 1), g m ∈ E := fun m => hE_cover (g m) (hSm_sub m _ (hg m)).1
      have hg_inj : Function.Injective g := by
        intro m1 m2 hgeq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := (hSm_sub m1 _ (hg m1)).2.2
          have h2 := (hSm_sub m2 _ (hg m2)).2.1
          rw [hgeq] at h1
          have hm12 : ((m1.val : ℝ) + 1) ≤ (m2.val : ℝ) := by exact_mod_cast hlt
          have hdiv : ((m1.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ (m2.val : ℝ) / ((N : ℝ) + 1) := by
            gcongr
          have hmul : (((m1.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) ≤
              ((m2.val : ℝ) / ((N : ℝ) + 1)) * (β - α) :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt (sub_pos.mpr hαβ))
          linarith
        · have h1 := (hSm_sub m2 _ (hg m2)).2.2
          have h2 := (hSm_sub m1 _ (hg m1)).2.1
          rw [hgeq] at h2
          have hm21 : ((m2.val : ℝ) + 1) ≤ (m1.val : ℝ) := by exact_mod_cast hgt
          have hdiv : ((m2.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ (m1.val : ℝ) / ((N : ℝ) + 1) := by
            gcongr
          have hmul : (((m2.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) ≤
              ((m1.val : ℝ) / ((N : ℝ) + 1)) * (β - α) :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt (sub_pos.mpr hαβ))
          linarith
      have hcard : N + 1 ≤ E.card := by
        calc
          N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := by simp
          _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ E.card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hgE m)
      omega
    rcases hex_empty with ⟨m0, hm0⟩
    rcases hF.2 (Sm m0) (hSm_ne m0) hm0 with ⟨u, hu0, huw⟩
    refine ⟨u, hu0, ?_⟩
    -- polyWidth (Sm m0) u = (1 / (N + 1)) * polyWidth S u
    have hdot_fm : ∀ x : RealPt r, dotIR u (f_m m0 x) =
        (((N - m0.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * dotIR u a +
        ((m0.val : ℝ) / ((N : ℝ) + 1)) * dotIR u b +
        (1 / ((N : ℝ) + 1)) * dotIR u x := by
      intro x
      unfold dotIR f_m
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    let c0 : ℝ := (((N - m0.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * dotIR u a +
        ((m0.val : ℝ) / ((N : ℝ) + 1)) * dotIR u b
    have hsup_eq : (Sm m0).sup' (hSm_ne m0) (dotIR u) = c0 + (1 / ((N : ℝ) + 1)) * S.sup' hS (dotIR u) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        rw [hdot_fm x]
        have hx := Finset.le_sup' (dotIR u) hxS
        dsimp only [c0]; gcongr
      · rcases Finset.exists_mem_eq_sup' hS (dotIR u) with ⟨x, hxS, hxeq⟩
        rw [hxeq]
        have hmem : f_m m0 x ∈ Sm m0 := Finset.mem_image_of_mem _ hxS
        have hle := Finset.le_sup' (dotIR u) hmem
        rw [hdot_fm x] at hle
        exact hle
    have hinf_eq : (Sm m0).inf' (hSm_ne m0) (dotIR u) = c0 + (1 / ((N : ℝ) + 1)) * S.inf' hS (dotIR u) := by
      apply le_antisymm
      · rcases Finset.exists_mem_eq_inf' hS (dotIR u) with ⟨x, hxS, hxeq⟩
        rw [hxeq]
        have hmem : f_m m0 x ∈ Sm m0 := Finset.mem_image_of_mem _ hxS
        have hle := Finset.inf'_le (dotIR u) hmem
        rw [hdot_fm x] at hle
        exact hle
      · rw [Finset.le_inf'_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        rw [hdot_fm x]
        have hx := Finset.inf'_le (dotIR u) hxS
        dsimp only [c0]; gcongr
    unfold polyWidth at huw ⊢
    rw [hsup_eq, hinf_eq] at huw
    have hscale : (1 / ((N : ℝ) + 1)) * (S.sup' hS (dotIR u) - S.inf' hS (dotIR u)) ≤ F := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hscale (le_of_lt hN1_pos)
    have hlhs : ((N : ℝ) + 1) * ((1 / ((N : ℝ) + 1)) * (S.sup' hS (dotIR u) - S.inf' hS (dotIR u))) =
        S.sup' hS (dotIR u) - S.inf' hS (dotIR u) := by
      field_simp [ne_of_gt hN1_pos]
    linarith
  · push Not at hInt
    rcases hF.2 S hS (fun z => hInt (coePt z)) with ⟨u, hu0, huw⟩
    refine ⟨u, hu0, le_trans huw ?_⟩
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [hF.1]

/-! ### 2. Quotient Eta-Inequality (All Dimensions r >= 1) -/

/-- Pair a vector u in R^r and scalar alpha in R into EuclideanSpace R (Fin (r + 1)). -/
def pairEuc {r : ℕ} (u : RealPt r) (α : ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.equiv 2 (Fin (r + 1) → ℝ) |>.symm (Fin.snoc u α)

/-- Coordinate evaluation of a linearly parametrized family on EuclideanSpace R (Fin (r + 1)). -/
def paramEval {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v : EuclideanSpace ℝ (Fin (r + 1))) (i : Fin s) : ℝ :=
  (∑ j : Fin r, v (Fin.castSucc j) * c i j) + v (Fin.last r) * lam i

lemma paramEval_pairEuc {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (u : RealPt r) (α : ℝ) (i : Fin s) :
    paramEval lam c (pairEuc u α) i = dotR u (c i) + α * lam i := by
  unfold paramEval pairEuc dotR
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Span (max - min) of paramEval over i in Fin s. -/
def paramSpan {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v : EuclideanSpace ℝ (Fin (r + 1))) : ℝ :=
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne (paramEval lam c v) - Finset.univ.inf' hne (paramEval lam c v)

/-- The relation subspace V subset R^(r+1) where paramEval is independent of i. -/
def relSubspace {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (r + 1))) where
  carrier := { v | ∀ i j : Fin s, paramEval lam c v i = paramEval lam c v j }
  add_mem' := by
    intro v1 v2 h1 h2 i j
    unfold paramEval at h1 h2 ⊢
    have hv1 := h1 i j
    have hv2 := h2 i j
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    linarith
  zero_mem' := by
    intro i j; unfold paramEval; simp
  smul_mem' := by
    intro t v hv i j
    unfold paramEval at hv ⊢
    have h := hv i j
    simp only [PiLp.smul_apply, smul_eq_mul]
    have s1 : ∀ k : Fin s, (∑ l : Fin r, (t * v (Fin.castSucc l)) * c k l) +
        (t * v (Fin.last r)) * lam k =
        t * ((∑ l : Fin r, v (Fin.castSucc l) * c k l) + v (Fin.last r) * lam k) := by
      intro k; rw [mul_add, Finset.mul_sum]
      have hA : ∑ l : Fin r, (t * v (Fin.castSucc l)) * c k l =
          ∑ l : Fin r, t * (v (Fin.castSucc l) * c k l) :=
        Finset.sum_congr rfl (fun l _ => by ring)
      rw [hA]; ring
    rw [s1 i, s1 j, h]

lemma paramEval_continuous {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r) (i : Fin s) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (r + 1)) => paramEval lam c v i) := by
  unfold paramEval
  apply Continuous.add
  · apply continuous_finsetSum
    intro j _
    exact (PiLp.continuous_apply 2 _ (Fin.castSucc j)).mul continuous_const
  · exact (PiLp.continuous_apply 2 _ (Fin.last r)).mul continuous_const

lemma paramSpan_continuous {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    Continuous (paramSpan hs lam c) := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  unfold paramSpan
  apply Continuous.sub
  · exact Continuous.finset_sup'_apply hne (fun i _ => paramEval_continuous lam c i)
  · exact Continuous.finset_inf'_apply hne (fun i _ => paramEval_continuous lam c i)

lemma paramSpan_add_rel {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v w : EuclideanSpace ℝ (Fin (r + 1))) (hw : w ∈ relSubspace lam c) :
    paramSpan hs lam c (v + w) = paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let i0 : Fin s := ⟨0, hs⟩
  let γ : ℝ := paramEval lam c w i0
  have hshift : ∀ i : Fin s, paramEval lam c (v + w) i = paramEval lam c v i + γ := by
    intro i
    have hwi : paramEval lam c w i = γ := hw i i0
    unfold paramEval at hwi ⊢
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    linarith
  have hsup : Finset.univ.sup' hne (paramEval lam c (v + w)) =
      Finset.univ.sup' hne (paramEval lam c v) + γ := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [hshift i]
      linarith [Finset.le_sup' (paramEval lam c v) (Finset.mem_univ i)]
    · rcases Finset.exists_mem_eq_sup' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hshift i]
      exact Finset.le_sup' (paramEval lam c (v + w)) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' hne (paramEval lam c (v + w)) =
      Finset.univ.inf' hne (paramEval lam c v) + γ := by
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hshift i]
      exact Finset.inf'_le (paramEval lam c (v + w)) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]; intro i _; rw [hshift i]
      linarith [Finset.inf'_le (paramEval lam c v) (Finset.mem_univ i)]
  unfold paramSpan
  linarith

lemma paramSpan_smul_nonneg {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin (r + 1))) :
    paramSpan hs lam c (t • v) = t * paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hsmul : ∀ i : Fin s, paramEval lam c (t • v) i = t * paramEval lam c v i := by
    intro i; unfold paramEval
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have hA : ∑ l : Fin r, (t * v (Fin.castSucc l)) * c i l =
        ∑ l : Fin r, t * (v (Fin.castSucc l) * c i l) :=
      Finset.sum_congr rfl (fun l _ => by ring)
    rw [hA]; ring
  have hsup : Finset.univ.sup' hne (paramEval lam c (t • v)) =
      t * Finset.univ.sup' hne (paramEval lam c v) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [hsmul i]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (paramEval lam c v) (Finset.mem_univ i)) ht
    · rcases Finset.exists_mem_eq_sup' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hsmul i]
      exact Finset.le_sup' (paramEval lam c (t • v)) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' hne (paramEval lam c (t • v)) =
      t * Finset.univ.inf' hne (paramEval lam c v) := by
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hsmul i]
      exact Finset.inf'_le (paramEval lam c (t • v)) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]; intro i _; rw [hsmul i]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le (paramEval lam c v) (Finset.mem_univ i)) ht
  change Finset.univ.sup' hne (paramEval lam c (t • v)) - Finset.univ.inf' hne (paramEval lam c (t • v)) =
    t * (Finset.univ.sup' hne (paramEval lam c v) - Finset.univ.inf' hne (paramEval lam c v))
  rw [hsup, hinf]; ring

lemma paramSpan_pos_of_not_mem {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    {v : EuclideanSpace ℝ (Fin (r + 1))} (hv : v ∉ relSubspace lam c) :
    0 < paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hne_val : ∃ i j : Fin s, paramEval lam c v i ≠ paramEval lam c v j := by
    by_contra h
    push Not at h
    exact hv h
  rcases hne_val with ⟨i, j, hij⟩
  unfold paramSpan
  have hi_le : paramEval lam c v i ≤ Finset.univ.sup' hne (paramEval lam c v) :=
    Finset.le_sup' _ (Finset.mem_univ i)
  have hj_le : paramEval lam c v j ≤ Finset.univ.sup' hne (paramEval lam c v) :=
    Finset.le_sup' _ (Finset.mem_univ j)
  have hinf_i : Finset.univ.inf' hne (paramEval lam c v) ≤ paramEval lam c v i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hinf_j : Finset.univ.inf' hne (paramEval lam c v) ≤ paramEval lam c v j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  rcases lt_or_gt_of_ne hij with hlt | hgt <;> linarith

/-- Theorem 2 (Quotient Eta-Inequality):
    There exists eta > 0 such that for every v in R^(r+1),
    paramSpan(v) >= eta * ||proj_{V^perp}(v)||. -/
theorem eta_inequality {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    ∃ η : ℝ, 0 < η ∧
      ∀ v : EuclideanSpace ℝ (Fin (r + 1)),
        η * ‖((relSubspace lam c)ᗮ).starProjection v‖ ≤ paramSpan hs lam c v := by
  let V := relSubspace lam c
  let S_sph : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
    (Vᗮ : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩ Metric.sphere 0 1
  by_cases hne : S_sph.Nonempty
  · have hcomp : IsCompact S_sph :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).inter_left
        (Submodule.closed_of_finiteDimensional Vᗮ)
    rcases hcomp.exists_isMinOn hne (paramSpan_continuous hs lam c).continuousOn with
      ⟨v0, hv0_mem, hv0_min⟩
    have hv0_not_V : v0 ∉ V := by
      intro hv0V
      have hv0_perp : v0 ∈ Vᗮ := hv0_mem.1
      have hinner : inner ℝ v0 v0 = 0 := hv0_perp v0 hv0V
      have hzero : v0 = 0 := inner_self_eq_zero.mp hinner
      have hnorm : ‖v0‖ = 1 := by simpa [Metric.mem_sphere] using hv0_mem.2
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hη_pos : 0 < paramSpan hs lam c v0 := paramSpan_pos_of_not_mem hs lam c hv0_not_V
    refine ⟨paramSpan hs lam c v0, hη_pos, fun v => ?_⟩
    let v_par : EuclideanSpace ℝ (Fin (r + 1)) := V.starProjection v
    let v_perp : EuclideanSpace ℝ (Fin (r + 1)) := (Vᗮ).starProjection v
    have hv_decomp : v = v_perp + v_par := by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := V) v
      exact (add_comm (V.starProjection v) ((Vᗮ).starProjection v) ▸ h).symm
    have hspan_eq : paramSpan hs lam c v = paramSpan hs lam c v_perp := by
      rw [hv_decomp]
      exact paramSpan_add_rel hs lam c v_perp v_par (Submodule.starProjection_apply_mem V v)
    rw [hspan_eq]
    by_cases hzp : ‖v_perp‖ = 0
    · change paramSpan hs lam c v0 * ‖v_perp‖ ≤ paramSpan hs lam c v_perp
      rw [hzp, mul_zero]
      have hnorm0 : v_perp = 0 := norm_eq_zero.mp hzp
      rw [hnorm0]
      have h0 : ∀ i : Fin s, paramEval lam c 0 i = 0 := fun i => by unfold paramEval; simp
      let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      change 0 ≤ Finset.univ.sup' hne_s (paramEval lam c 0) - Finset.univ.inf' hne_s (paramEval lam c 0)
      have hsup0 : Finset.univ.sup' hne_s (paramEval lam c 0) = 0 := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro i _; rw [h0 i]
        · rw [← h0 ⟨0, hs⟩]; exact Finset.le_sup' _ (Finset.mem_univ _)
      have hinf0 : Finset.univ.inf' hne_s (paramEval lam c 0) = 0 := by
        apply le_antisymm
        · rw [← h0 ⟨0, hs⟩]; exact Finset.inf'_le _ (Finset.mem_univ _)
        · rw [Finset.le_inf'_iff]; intro i _; rw [h0 i]
      linarith
    · have hnorm_pos : 0 < ‖v_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzp)
      let unit_v : EuclideanSpace ℝ (Fin (r + 1)) := (‖v_perp‖⁻¹) • v_perp
      have hunit_mem : unit_v ∈ S_sph := by
        refine ⟨(Vᗮ).smul_mem _ (Submodule.starProjection_apply_mem (Vᗮ) v), ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hmin : paramSpan hs lam c v0 ≤ paramSpan hs lam c unit_v := hv0_min hunit_mem
      have hscale : paramSpan hs lam c v_perp = ‖v_perp‖ * paramSpan hs lam c unit_v := by
        have h1 : v_perp = ‖v_perp‖ • unit_v := by
          simp [unit_v, smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos)]
        conv_lhs => rw [h1]
        exact paramSpan_smul_nonneg hs lam c (le_of_lt hnorm_pos) unit_v
      change paramSpan hs lam c v0 * ‖v_perp‖ ≤ paramSpan hs lam c v_perp
      rw [hscale]
      nlinarith
  · -- V^perp = {0}, so projection onto V^perp is always 0.
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    have hperp_zero : (Vᗮ).starProjection v = 0 := by
      by_contra hnz
      have hpos : 0 < ‖(Vᗮ).starProjection v‖ := norm_pos_iff.mpr hnz
      apply hne
      refine ⟨(‖(Vᗮ).starProjection v‖⁻¹) • ((Vᗮ).starProjection v), ?_, ?_⟩
      · exact (Vᗮ).smul_mem _ (Submodule.starProjection_apply_mem (Vᗮ) v)
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    change 1 * ‖(Vᗮ).starProjection v‖ ≤ paramSpan hs lam c v
    rw [hperp_zero, norm_zero, mul_zero]
    let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    unfold paramSpan
    have hle : Finset.univ.inf' hne_s (paramEval lam c v) ≤
        Finset.univ.sup' hne_s (paramEval lam c v) :=
      le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
        (Finset.le_sup' _ (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
    linarith

/-! ### 3. Discrete Coset Finiteness for Rational Subspaces -/

/-- Theorem 3 (Discrete Coset Finiteness):
    If B is an integer matrix and every z in a set S subset Z^n has |B z|_inf <= C,
    then the image B(S) subset Z^t is finite. -/
theorem discrete_coset_finiteness {t n : ℕ} (B : Matrix (Fin t) (Fin n) ℤ) (C : ℝ) :
    Set.Finite { w : Fin t → ℤ | ∃ z : Fin n → ℤ, B.mulVec z = w ∧ ∀ i : Fin t, |(w i : ℝ)| ≤ C } := by
  let M : ℤ := ⌈max C 0⌉
  have hsub : { w : Fin t → ℤ | ∃ z : Fin n → ℤ, B.mulVec z = w ∧ ∀ i : Fin t, |(w i : ℝ)| ≤ C } ⊆
      Set.pi Set.univ (fun _ : Fin t => Set.Icc (-M) M) := by
    intro w ⟨_, _, hbound⟩ i _
    have hi := hbound i
    have hC : C ≤ (M : ℝ) := le_trans (le_max_left C 0) (Int.le_ceil _)
    have h1 : -(M : ℝ) ≤ (w i : ℝ) := by linarith [(abs_le.mp hi).1]
    have h2 : (w i : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hi).2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact (Set.Finite.pi (fun _ => Set.finite_Icc (-M) M)).subset hsub

/-! ### 4. Step 5: Existence of Common Kernel Direction w in W_1 cap Z^r \ {0} -/

/-- Rational linear algebra helper: if a system of integer vectors u_i in Z^r (i in I)
    admits a nonzero real orthogonal vector theta in R^r \ {0}, then it admits a
    nonzero integer orthogonal vector w in Z^r \ {0}. -/
theorem exists_int_kernel_of_real_kernel {r : ℕ} {ι : Type*} (I : Finset ι) (u : ι → IntPt r)
    (θ : RealPt r) (hθ : θ ≠ 0) (horth : ∀ i ∈ I, dotIR (u i) θ = 0) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ i ∈ I, dotI (u i) w = 0 := by
  classical
  -- Consider the Q-linear map L : (Fin r -> Q) -> (I -> Q) given by dot products with u_i.
  -- Its base change to R has nontrivial kernel (containing theta), so its Q-rank < r,
  -- hence its Q-kernel is nontrivial; clearing denominators yields w in Z^r \ {0}.
  let A_Q : Matrix I (Fin r) ℚ := fun i j => (u i.1 j : ℚ)
  let A_R : Matrix I (Fin r) ℝ := fun i j => (u i.1 j : ℝ)
  have hkerR : ∃ v : Fin r → ℝ, v ≠ 0 ∧ A_R.mulVec v = 0 := by
    refine ⟨θ, hθ, ?_⟩
    funext ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A_R]
    exact horth i hi
  -- A nonzero real kernel vector forces a nonzero rational kernel vector.
  -- If ker(A_Q.mulVecLin) = ⊥, then A_Q.mulVecLin is injective over Q,
  -- so there is a left inverse matrix B_Q : Matrix (Fin r) I Q with B_Q * A_Q = 1,
  -- whose cast to R gives B_R * A_R = 1, contradicting A_R * θ = 0 with θ ≠ 0.
  have hkerQ : ∃ q : Fin r → ℚ, q ≠ 0 ∧ A_Q.mulVec q = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective A_Q.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hxz
      exact hno x hxz hx
    -- Injective linear map between finite-dimensional Q-vector spaces has a left inverse.
    rcases A_Q.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj) with
      ⟨g, hg⟩
    let B_Q : Matrix (Fin r) I ℚ := LinearMap.toMatrix' g
    have hBA_Q : B_Q * A_Q = 1 := by
      have h1 := congrArg LinearMap.toMatrix' hg
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
      have hAQ : LinearMap.toMatrix' A_Q.mulVecLin = A_Q := by
        ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hAQ] at h1
      exact h1
    let B_R : Matrix (Fin r) I ℝ := B_Q.map (algebraMap ℚ ℝ)
    have hAR_map : A_R = A_Q.map (algebraMap ℚ ℝ) := by
      ext i j; change (u i.1 j : ℝ) = (algebraMap ℚ ℝ) (u i.1 j : ℚ); simp
    have hBA_R : B_R * A_R = 1 := by
      rw [hAR_map, ← Matrix.map_mul, hBA_Q, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)]
    have hAR_θ : A_R.mulVec θ = 0 := by
      funext ⟨i, hi⟩; simp [Matrix.mulVec, dotProduct, A_R]; exact horth i hi
    have hθ0 : θ = 0 := by
      calc
        θ = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec θ := (Matrix.one_mulVec θ).symm
        _ = (B_R * A_R).mulVec θ := by rw [hBA_R]
        _ = B_R.mulVec (A_R.mulVec θ) := (Matrix.mulVec_mulVec θ B_R A_R).symm
        _ = B_R.mulVec 0 := by rw [hAR_θ]
        _ = 0 := Matrix.mulVec_zero _
    exact hθ hθ0
  rcases hkerQ with ⟨q, hq_ne, hq_ker⟩
  let D : ℤ := ∏ j : Fin r, ((q j).den : ℤ)
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro j _
    exact_mod_cast (q j).pos
  let w : IntPt r := fun j => (D / ((q j).den : ℤ)) * (q j).num
  have hw_coe : ∀ j : Fin r, (w j : ℚ) = (D : ℚ) * q j := by
    intro j
    have hdvd : ((q j).den : ℤ) ∣ D :=
      Finset.dvd_prod_of_mem (fun k => ((q k).den : ℤ)) (Finset.mem_univ j)
    have hden_ne : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
    have hmul : ((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel hdvd
    calc
      (w j : ℚ) = ((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).num : ℚ) := by push_cast [w]; rfl
      _ = (((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).den : ℚ)) * ((q j).num / (q j).den : ℚ) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * q j := by rw [hmul, Rat.num_div_den]
  refine ⟨w, ?_, ?_⟩
  · intro hw0
    apply hq_ne
    funext j
    have hj : (w j : ℚ) = 0 := by simp [hw0]
    rw [hw_coe j] at hj
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD_pos
    exact (mul_eq_zero.mp hj).resolve_left hD_ne
  · intro i hi
    have hQ : (dotI (u i) w : ℚ) = 0 := by
      unfold dotI
      push_cast
      calc
        ∑ j : Fin r, (u i j : ℚ) * (w j : ℚ)
          = ∑ j : Fin r, (u i j : ℚ) * ((D : ℚ) * q j) := by
              apply Finset.sum_congr rfl; intro j _; rw [hw_coe j]
        _ = (D : ℚ) * ∑ j : Fin r, (u i j : ℚ) * q j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (D : ℚ) * (A_Q.mulVec q ⟨i, hi⟩) := rfl
        _ = 0 := by rw [hq_ker]; simp
    exact_mod_cast hQ

/-- Theorem 4 (Step 5: Common Kernel Existence from Unbounded Flatness Sequence):
    If an infinite sequence y_n in Z^r with ||y_n|| -> infinity satisfies
    m_{i,n} * h_i * u_i · (y_n - a_i) = s_i - q_i · y_n with |m_{i,n}| -> infinity
    for every i in I, then there exists w in Z^r \ {0} orthogonal to all u_i (i in I). -/
theorem step5_common_kernel_exists {r : ℕ} {ι : Type*} (I : Finset ι)
    (u : ι → IntPt r) (a : ι → RealPt r) (h : ι → ℤ) (hh : ∀ i ∈ I, h i ≠ 0)
    (q : ι → IntPt r) (s : ι → ℤ)
    (y : ℕ → IntPt r) (m : ι → ℕ → ℤ)
    (hy_norm : Filter.Tendsto (fun n => ‖(WithLp.equiv 2 (Fin r → ℝ)).symm (coePt (y n))‖)
      Filter.atTop Filter.atTop)
    (hm_inf : ∀ i ∈ I, Filter.Tendsto (fun n => |(m i n : ℝ)|) Filter.atTop Filter.atTop)
    (heq : ∀ i ∈ I, ∀ n : ℕ,
      (m i n : ℝ) * (h i : ℝ) * dotIR (u i) (fun j => (y n j : ℝ) - a i j) =
        (s i : ℝ) - dotIR (q i) (coePt (y n))) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ i ∈ I, dotI (u i) w = 0 := by
  let ynE : ℕ → EuclideanSpace ℝ (Fin r) := fun n =>
    (WithLp.equiv 2 (Fin r → ℝ)).symm (coePt (y n))
  -- Eventually ||ynE n|| >= 1
  have hev_pos : ∀ᶠ n in Filter.atTop, 1 ≤ ‖ynE n‖ :=
    hy_norm.eventually (Filter.eventually_ge_atTop 1)
  rcases Filter.eventually_atTop.mp hev_pos with ⟨N0, hN0⟩
  let unitSeq : ℕ → EuclideanSpace ℝ (Fin r) := fun k =>
    (‖ynE (k + N0)‖⁻¹) • ynE (k + N0)
  have hunit_mem : ∀ k, unitSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    intro k
    have hpos : 0 < ‖ynE (k + N0)‖ := lt_of_lt_of_le zero_lt_one (hN0 (k + N0) (Nat.le_add_left N0 k))
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) := isCompact_sphere 0 1
  rcases hcomp.tendsto_subseq hunit_mem with ⟨θ, hθ_sph, φ, hφ_mono, hφ_lim⟩
  have hθ_ne : (fun j => θ j) ≠ 0 := by
    intro h0
    have hnorm : ‖θ‖ = 1 := by simpa [Metric.mem_sphere] using hθ_sph
    have hθ0 : θ = 0 := by ext j; exact congrFun h0 j
    rw [hθ0, norm_zero] at hnorm
    norm_num at hnorm
  apply exists_int_kernel_of_real_kernel I u (fun j => θ j) hθ_ne
  intro i hi
  -- Show dotIR (u i) (unitSeq (φ k)) -> dotIR (u i) θ and also -> 0.
  have hdot_cont : Continuous (fun v : EuclideanSpace ℝ (Fin r) => dotIR (u i) (fun j => v j)) := by
    unfold dotIR
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (PiLp.continuous_apply 2 _ j)
  have hlim1 : Filter.Tendsto (fun k => dotIR (u i) (fun j => unitSeq (φ k) j))
      Filter.atTop (nhds (dotIR (u i) (fun j => θ j))) :=
    (hdot_cont.tendsto θ).comp hφ_lim
  -- Bound |dotIR (u i) (unitSeq (φ k))| -> 0 from heq.
  let idx : ℕ → ℕ := fun k => φ k + N0
  have hidx_top : Filter.Tendsto idx Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop) b] with k hk
    exact le_trans hk (Nat.le_add_right _ _)
  have hyn_top : Filter.Tendsto (fun k => ‖ynE (idx k)‖) Filter.atTop Filter.atTop :=
    hy_norm.comp hidx_top
  have hm_top : Filter.Tendsto (fun k => |(m i (idx k) : ℝ)|) Filter.atTop Filter.atTop :=
    (hm_inf i hi).comp hidx_top
  let Cq : ℝ := ∑ j : Fin r, |(q i j : ℝ)|
  let Ca : ℝ := |dotIR (u i) (a i)|
  have hbound : ∀ k, |(m i (idx k) : ℝ)| ≥ 1 →
      |dotIR (u i) (fun j => unitSeq (φ k) j)| ≤
        Ca / ‖ynE (idx k)‖ + (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|) := by
    intro k hm1
    have hyn_pos : 0 < ‖ynE (idx k)‖ :=
      lt_of_lt_of_le zero_lt_one (hN0 (idx k) (Nat.le_add_left N0 (φ k)))
    have hhi_pos : 0 < |(h i : ℝ)| := abs_pos.mpr (by exact_mod_cast hh i hi)
    have hmh_pos : 0 < |(m i (idx k) : ℝ)| * |(h i : ℝ)| := mul_pos (by linarith) hhi_pos
    have hmh_ne : (m i (idx k) : ℝ) * (h i : ℝ) ≠ 0 := by
      intro hz; have := congrArg abs hz; rw [abs_mul, abs_zero] at this; linarith
    have heqk := heq i hi (idx k)
    have hsplit : dotIR (u i) (fun j => (y (idx k) j : ℝ) - a i j) =
        dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i) := by
      unfold dotIR coePt; simp [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit] at heqk
    have hunit_dot : dotIR (u i) (fun j => unitSeq (φ k) j) =
        dotIR (u i) (coePt (y (idx k))) / ‖ynE (idx k)‖ := by
      unfold dotIR unitSeq
      simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      change (u i j : ℝ) * (‖ynE (idx k)‖⁻¹ * (y (idx k) j : ℝ)) =
        ‖ynE (idx k)‖⁻¹ * ((u i j : ℝ) * (y (idx k) j : ℝ))
      ring
    have hsolve : dotIR (u i) (coePt (y (idx k))) =
        dotIR (u i) (a i) + ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) /
          ((m i (idx k) : ℝ) * (h i : ℝ)) := by
      have h1 : (dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i)) *
          ((m i (idx k) : ℝ) * (h i : ℝ)) =
          (s i : ℝ) - dotIR (q i) (coePt (y (idx k))) := by linarith [heqk]
      have h2 : dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i) =
          ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) /
            ((m i (idx k) : ℝ) * (h i : ℝ)) := eq_div_of_mul_eq hmh_ne h1
      linarith
    rw [hunit_dot, hsolve, add_div]
    have hq_le : |dotIR (q i) (coePt (y (idx k)))| ≤ Cq * ‖ynE (idx k)‖ := by
      unfold dotIR coePt
      calc
        |∑ j : Fin r, (q i j : ℝ) * (y (idx k) j : ℝ)|
          ≤ ∑ j : Fin r, |(q i j : ℝ) * (y (idx k) j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin r, |(q i j : ℝ)| * |(y (idx k) j : ℝ)| := by
              apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
        _ ≤ ∑ j : Fin r, |(q i j : ℝ)| * ‖ynE (idx k)‖ := by
              apply Finset.sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hcoord : ‖ynE (idx k) j‖ ≤ ‖ynE (idx k)‖ := PiLp.norm_apply_le _ j
              simpa [ynE, coePt, Real.norm_eq_abs] using hcoord
        _ = Cq * ‖ynE (idx k)‖ := (Finset.sum_mul _ _ _).symm
    calc
      |dotIR (u i) (a i) / ‖ynE (idx k)‖ +
          ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) / ((m i (idx k) : ℝ) * (h i : ℝ)) /
            ‖ynE (idx k)‖|
        ≤ |dotIR (u i) (a i) / ‖ynE (idx k)‖| +
          |((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) / ((m i (idx k) : ℝ) * (h i : ℝ)) /
            ‖ynE (idx k)‖| := abs_add_le _ _
      _ = Ca / ‖ynE (idx k)‖ +
          |(s i : ℝ) - dotIR (q i) (coePt (y (idx k)))| /
            (|(m i (idx k) : ℝ)| * |(h i : ℝ)| * ‖ynE (idx k)‖) := by
          rw [abs_div, abs_div, abs_div, abs_mul, abs_of_pos hyn_pos, div_div]
      _ ≤ Ca / ‖ynE (idx k)‖ +
          (|(s i : ℝ)| + Cq * ‖ynE (idx k)‖) /
            (|(m i (idx k) : ℝ)| * |(h i : ℝ)| * ‖ynE (idx k)‖) := by
          gcongr
          calc
            |(s i : ℝ) - dotIR (q i) (coePt (y (idx k)))|
              ≤ |(s i : ℝ)| + |dotIR (q i) (coePt (y (idx k)))| := abs_sub _ _
            _ ≤ |(s i : ℝ)| + Cq * ‖ynE (idx k)‖ := by linarith
      _ = Ca / ‖ynE (idx k)‖ +
          (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|) := by
          congr 1
          field_simp [ne_of_gt hyn_pos, ne_of_gt hmh_pos]
  have hlim_rhs : Filter.Tendsto (fun k =>
      Ca / ‖ynE (idx k)‖ + (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => Ca / ‖ynE (idx k)‖) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hyn_top
    have h2a : Filter.Tendsto (fun k => |(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) Filter.atTop (nhds (0 + Cq)) :=
      (tendsto_const_nhds.div_atTop hyn_top).add tendsto_const_nhds
    have hhi_pos : 0 < |(h i : ℝ)| := abs_pos.mpr (by exact_mod_cast hh i hi)
    have h2b : Filter.Tendsto (fun k => |(m i (idx k) : ℝ)| * |(h i : ℝ)|) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hhi_pos hm_top
    have h2 : Filter.Tendsto (fun k => (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|))
        Filter.atTop (nhds 0) :=
      h2a.div_atTop h2b
    simpa using h1.add h2
  have hlim0 : Filter.Tendsto (fun k => |dotIR (u i) (fun j => unitSeq (φ k) j)|) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 1)] with k hk
      exact hbound k hk
    · exact hlim_rhs
  have hlim_abs := hlim1.abs
  have habs0 : |dotIR (u i) (fun j => θ j)| = 0 := tendsto_nhds_unique hlim_abs hlim0
  exact abs_eq_zero.mp habs0

/-! ### 5. Step 7: Universal Arithmetic-Line Closure Theorem (All Dimensions d = r + m) -/

/-- Split an integer point in Z^(r + m) into (x' in Z^r, x'' in Z^m). -/
def splitL {r m : ℕ} (x : IntPt (r + m)) : IntPt r := fun i => x (Fin.castAdd m i)
def splitR {r m : ℕ} (x : IntPt (r + m)) : IntPt m := fun j => x (Fin.natAdd r j)
def joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : IntPt (r + m) := Fin.addCases x' x''

lemma splitL_joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : splitL (joinI x' x'') = x' := by
  funext i; simp [splitL, joinI]

lemma splitR_joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : splitR (joinI x' x'') = x'' := by
  funext j; simp [splitR, joinI]

lemma joinI_split {r m : ℕ} (x : IntPt (r + m)) : joinI (splitL x) (splitR x) = x := by
  funext k
  refine Fin.addCases (fun i => by simp [joinI, splitL]) (fun j => by simp [joinI, splitR]) k

/-- Algebraic slice certificate at a fixed projection value z'' in Z^m relative to p0 and w.
    Covers all three exhaustive cases of Theorem A:
    1. Pure translate (constant lambda_0 in Q with denominator dividing M_slice),
    2. Perpendicular non-translate (b in U cap Z^r with b · w = 0 and D * b · (p0 - a) = Delta != 0),
    3. Rank >= 2 non-perpendicular non-translate (b1, b2 in U cap Z^r with 2x2 minor Delta != 0). -/
structure SliceLineCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m) where
  M_slice : ℕ
  M_pos : 0 < M_slice
  /-- Any integer point z = (z', z'') in conv(X union {(p0 + k*M*w, 0)}) with weight lam
      has M_slice * lam in Z (when M_slice divides M), and satisfies the vanishing / recovery rules. -/
  lam_mul_int : ∀ (M : ℕ) (k : ℤ) (z' : IntPt r) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    (M_slice : ℤ) ∣ (M : ℤ) →
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    (∀ i : Fin r, w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
      ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ)) →
    ∃ n : ℤ, (M : ℝ) * w0 = (n : ℝ)
  zero_on_X : ∀ (z' : IntPt r) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    joinI z' z'' ∈ X →
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    (∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ)) →
    w0 = 0
  one_on_p0 : z'' = 0 → ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = 0) →
    (∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (p0 i : ℝ)) →
    w0 = 1
  line_disjoint_X : z'' = 0 → ∀ (M : ℕ) (k : ℤ),
    joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 ∉ X

/-- Construct a SliceLineCert for Case 1 (Pure Translate: w0 = lam0 constant on Lambda(z'')). -/
def mkPureTranslateCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (lam0 : ℚ)
    (hconst : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      w0 = (lam0 : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := lam0.den
  M_pos := lam0.pos
  lam_mul_int := by
    intro M _ _ w0 wt hdvd hw0 hwt hsum hproj _
    have hlam := hconst w0 wt hw0 hwt hsum hproj
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * lam0.num, ?_⟩
    rw [hlam]
    have hqR : (M : ℝ) = (lam0.den : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hden_ne : (lam0.den : ℝ) ≠ 0 := by exact_mod_cast lam0.den_nz
    have hrat : (lam0 : ℝ) = (lam0.num : ℝ) / (lam0.den : ℝ) := by
      rw [Rat.cast_def]
    rw [hqR, hrat]
    push_cast
    field_simp [hden_ne]
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj _
    -- Weight 1 on joinI z' z'' in X gives w0' = 0 in Lambda(z''), hence lam0 = 0.
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have h0 : (0 : ℝ) = (lam0 : ℝ) := by
      apply hconst 0 wt0 (le_refl 0)
      · intro x _; dsimp only [wt0]; split_ifs <;> norm_num
      · simp [wt0, hmem]
      · intro j
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
            if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp only [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hmem, splitR_joinI]
    rw [hconst w0 wt hw0 hwt hsum hproj, ← h0]
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj _
    have h1 : (1 : ℝ) = (lam0 : ℝ) := by
      apply hconst 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp [hz0]
    rw [hconst w0 wt hw0 hwt hsum (by simpa [hz0] using hproj), ← h1]
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let yk : IntPt (r + m) := joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have h0 : (0 : ℝ) = (lam0 : ℝ) := by
      apply hconst 0 wt0 (le_refl 0)
      · intro x _; dsimp only [wt0]; split_ifs <;> norm_num
      · simp [wt0, hyk_mem]
      · intro j
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp only [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitR_joinI, hz0]
    have h1 : (1 : ℝ) = (lam0 : ℝ) := by
      apply hconst 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp [hz0]
    linarith

/-- Construct a SliceLineCert for Case 2 (Perpendicular Non-Translate: b · w = 0, b · (p0 - a) != 0). -/
noncomputable def mkPerpSliceCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (b : IntPt r) (a : RatPt r) (γ : ℚ) (D : ℕ) (_hD_pos : 0 < D)
    (hbw : dotI b w = 0)
    (hrel : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ))
    (hγ_int : ∃ γI : ℤ, (D : ℝ) * (γ : ℝ) = (γI : ℝ))
    (hΔ_int : ∃ Δ : ℤ, Δ ≠ 0 ∧
      (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (Δ : ℝ))
    (hγ0 : z'' = 0 → (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := (Classical.choose hΔ_int).natAbs
  M_pos := Int.natAbs_pos.mpr (Classical.choose_spec hΔ_int).1
  lam_mul_int := by
    intro M k z' w0 wt hdvd hw0 hwt hsum hproj hcoord
    let Δ : ℤ := Classical.choose hΔ_int
    have hΔ_spec := Classical.choose_spec hΔ_int
    rcases hγ_int with ⟨γI, hγI⟩
    have hdot_z : (dotI b z' : ℝ) =
        w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
        ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
        unfold dotI; push_cast; rfl
      rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
              ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = (∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i : ℝ) + (k : ℝ) * ((M : ℝ) * (w i : ℝ))))) +
            (∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            w0 * (k : ℝ) * (M : ℝ) * (∑ i : Fin r, (b i : ℝ) * (w i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              congr 1
              · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
            ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    rw [hbw, Int.cast_zero, mul_zero, add_zero] at hdot_z
    have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
    have hdiff : (dotI b z' : ℝ) - (γ : ℝ) =
        w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) := by
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hmulD : ((D : ℤ) * dotI b z' - γI : ℤ) = w0 * (Δ : ℝ) := by
      push_cast
      calc
        (D : ℝ) * (dotI b z' : ℝ) - (γI : ℝ)
          = (D : ℝ) * ((dotI b z' : ℝ) - (γ : ℝ)) := by rw [← hγI]; ring
        _ = w0 * ((D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)))) := by
              rw [hdiff]; ring
        _ = w0 * (Δ : ℝ) := by rw [hΔ_spec.2]
    have hdvd_Δ : Δ ∣ (M : ℤ) := Int.natAbs_dvd.mp hdvd
    rcases hdvd_Δ with ⟨q, hq⟩
    refine ⟨q * ((D : ℤ) * dotI b z' - γI), ?_⟩
    have hqR : (M : ℝ) = (Δ : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast
    rw [hqR]
    have hmulD' : ((D : ℝ) * (dotI b z' : ℝ) - (γI : ℝ)) = w0 * (Δ : ℝ) := by
      push_cast at hmulD; exact hmulD
    rw [hmulD']; ring
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj hcoord
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have hbz' : (dotI b z' : ℝ) = (γ : ℝ) := by
      have h := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
        (by simp [wt0, hmem]) (fun j => by
          have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
              if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hmem, splitR_joinI])
      simp only [zero_mul, add_zero] at h
      have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
        have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
            if x = joinI z' z'' then (dotI b (splitL x) : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hmem, splitL_joinI]
      linarith
    have hdot_z : (dotI b z' : ℝ) =
        w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
        unfold dotI; push_cast; rfl
      rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hzero_prod : w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hne_sum : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
      intro hz
      have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
          ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
      have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hz, mul_zero]
      exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)
    exact (mul_eq_zero.mp hzero_prod).resolve_right hne_sum
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj hcoord
    have hdot_p0 : (dotI b p0 : ℝ) =
        w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      conv_lhs => rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    have hrel_eq := hrel w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)
    have hγ_eq := hγ0 hz0
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hprod : (1 - w0) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hne_sum : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
      intro hz
      have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
          ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
      have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hz, mul_zero]
      exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)
    have h1w : 1 - w0 = 0 := (mul_eq_zero.mp hprod).resolve_right hne_sum
    linarith
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let z' : IntPt r := fun i => p0 i + k * ((M : ℤ) * w i)
    let yk : IntPt (r + m) := joinI z' 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have hrel0 := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
      (by simp [wt0, hyk_mem]) (fun j => by
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitR_joinI, hz0])
    simp only [zero_mul, add_zero] at hrel0
    have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
      have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
          if x = yk then (dotI b (splitL x) : ℝ) else 0 := by
        intro x _; dsimp [wt0]; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hyk_mem, yk, splitL_joinI]
    have hbz' : dotI b z' = dotI b p0 + k * (M : ℤ) * dotI b w := by
      unfold dotI z'
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hbw, mul_zero, add_zero] at hbz'
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0 := by
      have h1 : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      have hγ_eq := hγ0 hz0
      have hbz'R : (dotI b z' : ℝ) = (dotI b p0 : ℝ) := by exact_mod_cast hbz'
      linarith
    have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
        ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
    have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hsub, mul_zero]
    exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)

/-- Construct a SliceLineCert for Case 3 (Rank >= 2 Non-Perpendicular Non-Translate:
    2x2 determinant Delta = A1 * B2 - A2 * B1 != 0 kills the k * M shift identically!). -/
noncomputable def mkMinor2SliceCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (b1 b2 : IntPt r) (a : RatPt r) (γ1 γ2 : ℚ) (D : ℕ) (_hD_pos : 0 < D)
    (hrel1 : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b1 (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b1 i : ℝ) * (a i : ℝ)) = (γ1 : ℝ))
    (hrel2 : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b2 (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b2 i : ℝ) * (a i : ℝ)) = (γ2 : ℝ))
    (hγ1_int : ∃ g1 : ℤ, (D : ℝ) * (γ1 : ℝ) = (g1 : ℝ))
    (hγ2_int : ∃ g2 : ℤ, (D : ℝ) * (γ2 : ℝ) = (g2 : ℝ))
    (hA1_int : ∃ A1 : ℤ, (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A1 : ℝ))
    (hA2_int : ∃ A2 : ℤ, (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A2 : ℝ))
    (hΔ_ne : (Classical.choose hA1_int) * ((D : ℤ) * dotI b2 w) -
             (Classical.choose hA2_int) * ((D : ℤ) * dotI b1 w) ≠ 0)
    (hγ0 : z'' = 0 →
      (γ1 : ℝ) = ∑ i : Fin r, (b1 i : ℝ) * (a i : ℝ) ∧
      (γ2 : ℝ) = ∑ i : Fin r, (b2 i : ℝ) * (a i : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := ((Classical.choose hA1_int) * ((D : ℤ) * dotI b2 w) -
              (Classical.choose hA2_int) * ((D : ℤ) * dotI b1 w)).natAbs
  M_pos := Int.natAbs_pos.mpr hΔ_ne
  lam_mul_int := by
    intro M k z' w0 wt hdvd hw0 hwt hsum hproj hcoord
    let A1 : ℤ := Classical.choose hA1_int
    let A2 : ℤ := Classical.choose hA2_int
    let B1 : ℤ := (D : ℤ) * dotI b1 w
    let B2 : ℤ := (D : ℤ) * dotI b2 w
    let Δ : ℤ := A1 * B2 - A2 * B1
    rcases hγ1_int with ⟨g1, hg1⟩
    rcases hγ2_int with ⟨g2, hg2⟩
    have hA1 := Classical.choose_spec hA1_int
    have hA2 := Classical.choose_spec hA2_int
    -- Helper to expand b · z'
    have hexpand : ∀ (b : IntPt r) (γ : ℚ) (g A : ℤ),
        (∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (D : ℝ) * (γ : ℝ) = (g : ℝ) →
        (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A : ℝ) →
        ((D : ℤ) * dotI b z' - g : ℤ) = w0 * ((A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℤ) * dotI b w : ℤ)) := by
      intro b γ g A hrel hg hA
      have hdot : (dotI b z' : ℝ) =
          w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
          ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
          unfold dotI; push_cast; rfl
        rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
                ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              w0 * (k : ℝ) * (M : ℝ) * (∑ i : Fin r, (b i : ℝ) * (w i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum, Finset.mul_sum]
                  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
              ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by unfold dotI; push_cast; rfl
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      push_cast
      have hdiff : (dotI b z' : ℝ) - (γ : ℝ) =
          w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) +
          w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) := by
        rw [hsub]; linarith
      calc
        (D : ℝ) * (dotI b z' : ℝ) - (g : ℝ)
          = (D : ℝ) * ((dotI b z' : ℝ) - (γ : ℝ)) := by rw [← hg]; ring
        _ = w0 * ((D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)))) +
            w0 * (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ)) := by rw [hdiff]; ring
        _ = w0 * ((A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ))) := by rw [hA]; ring
    have heq1 := hexpand b1 γ1 g1 A1 (hrel1 w0 wt hw0 hwt hsum hproj) hg1 hA1
    have heq2 := hexpand b2 γ2 g2 A2 (hrel2 w0 wt hw0 hwt hsum hproj) hg2 hA2
    let L : ℤ := B2 * ((D : ℤ) * dotI b1 z' - g1) - B1 * ((D : ℤ) * dotI b2 z' - g2)
    have hL : (L : ℝ) = w0 * (Δ : ℝ) := by
      dsimp only [L, Δ, B1, B2]
      push_cast
      have h1 : ((D : ℤ) * dotI b1 z' - g1 : ℤ) =
          w0 * ((A1 : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b1 w : ℝ))) := by
        simpa using heq1
      have h2 : ((D : ℤ) * dotI b2 z' - g2 : ℤ) =
          w0 * ((A2 : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b2 w : ℝ))) := by
        simpa using heq2
      push_cast at h1 h2
      linear_combination ((D : ℝ) * (dotI b2 w : ℝ)) * h1 - ((D : ℝ) * (dotI b1 w : ℝ)) * h2
    have hdvd_Δ : Δ ∣ (M : ℤ) := Int.natAbs_dvd.mp hdvd
    rcases hdvd_Δ with ⟨q, hq⟩
    refine ⟨q * L, ?_⟩
    have hqR : (M : ℝ) = (Δ : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast
    rw [hqR, hL]
    ring
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj hcoord
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have hzero_b : ∀ (b : IntPt r) (γ : ℚ),
        (∀ (w0' : ℝ) (wt' : IntPt (r + m) → ℝ), 0 ≤ w0' → (∀ x ∈ X, 0 ≤ wt' x) → w0' + ∑ x ∈ X, wt' x = 1 →
          (∀ j : Fin m, ∑ x ∈ X, wt' x * (splitR x j : ℝ) = (z'' j : ℝ)) →
          ∑ x ∈ X, wt' x * (dotI b (splitL x) : ℝ) + w0' * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      intro b γ hrel
      have hbz' : (dotI b z' : ℝ) = (γ : ℝ) := by
        have h := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
          (by simp [wt0, hmem]) (fun j => by
            have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
                if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
              intro x _; dsimp [wt0]; split_ifs <;> ring
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hmem, splitR_joinI])
        simp only [zero_mul, add_zero] at h
        have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
          have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
              if x = joinI z' z'' then (dotI b (splitL x) : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hmem, splitL_joinI]
        linarith
      have hdot_z : (dotI b z' : ℝ) =
          w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
          unfold dotI; push_cast; rfl
        rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
                unfold dotI; push_cast; rfl
      have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hz1 := hzero_b b1 γ1 hrel1
    have hz2 := hzero_b b2 γ2 hrel2
    -- At least one of A1, A2 is nonzero since A1 * B2 - A2 * B1 != 0.
    by_cases h1 : ∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0
    · have hA1_0 : Classical.choose hA1_int = 0 := by
        have h : (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
            ((Classical.choose hA1_int : ℤ) : ℝ) := Classical.choose_spec hA1_int
        have h0 : ((Classical.choose hA1_int : ℤ) : ℝ) = 0 := by rw [← h, h1, mul_zero]
        exact_mod_cast h0
      have h2_ne : ∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
        intro h2
        have hA2_0 : Classical.choose hA2_int = 0 := by
          have h : (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
              ((Classical.choose hA2_int : ℤ) : ℝ) := Classical.choose_spec hA2_int
          have h0 : ((Classical.choose hA2_int : ℤ) : ℝ) = 0 := by rw [← h, h2, mul_zero]
          exact_mod_cast h0
        apply hΔ_ne; rw [hA1_0, hA2_0]; ring
      exact (mul_eq_zero.mp hz2).resolve_right h2_ne
    · exact (mul_eq_zero.mp hz1).resolve_right h1
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj hcoord
    have hone_b : ∀ (b : IntPt r) (γ : ℚ),
        (∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) →
        (1 - w0) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      intro b γ hrel hγ_eq
      have hdot_p0 : (dotI b p0 : ℝ) =
          w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
          unfold dotI; push_cast; rfl
        conv_lhs => rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
                unfold dotI; push_cast; rfl
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have h1 := hone_b b1 γ1 (hrel1 w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)) (hγ0 hz0).1
    have h2 := hone_b b2 γ2 (hrel2 w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)) (hγ0 hz0).2
    by_cases hs1 : ∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0
    · have hA1_0 : Classical.choose hA1_int = 0 := by
        have h : (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
            ((Classical.choose hA1_int : ℤ) : ℝ) := Classical.choose_spec hA1_int
        have h0 : ((Classical.choose hA1_int : ℤ) : ℝ) = 0 := by rw [← h, hs1, mul_zero]
        exact_mod_cast h0
      have hs2 : ∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
        intro h2z
        have hA2_0 : Classical.choose hA2_int = 0 := by
          have h : (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
              ((Classical.choose hA2_int : ℤ) : ℝ) := Classical.choose_spec hA2_int
          have h0 : ((Classical.choose hA2_int : ℤ) : ℝ) = 0 := by rw [← h, h2z, mul_zero]
          exact_mod_cast h0
        apply hΔ_ne; rw [hA1_0, hA2_0]; ring
      have h1w : 1 - w0 = 0 := (mul_eq_zero.mp h2).resolve_right hs2
      linarith
    · have h1w : 1 - w0 = 0 := (mul_eq_zero.mp h1).resolve_right hs1
      linarith
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let z' : IntPt r := fun i => p0 i + k * ((M : ℤ) * w i)
    let yk : IntPt (r + m) := joinI z' 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have hvan : ∀ (b : IntPt r) (γ : ℚ) (A : ℤ),
        (∀ (w0' : ℝ) (wt' : IntPt (r + m) → ℝ), 0 ≤ w0' → (∀ x ∈ X, 0 ≤ wt' x) → w0' + ∑ x ∈ X, wt' x = 1 →
          (∀ j : Fin m, ∑ x ∈ X, wt' x * (splitR x j : ℝ) = (z'' j : ℝ)) →
          ∑ x ∈ X, wt' x * (dotI b (splitL x) : ℝ) + w0' * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) →
        (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A : ℝ) →
        A + k * (M : ℤ) * ((D : ℤ) * dotI b w) = 0 := by
      intro b γ A hrel hγ_eq hA
      have hrel0 := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
        (by simp [wt0, hyk_mem]) (fun j => by
          have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hyk_mem, yk, splitR_joinI, hz0])
      simp only [zero_mul, add_zero] at hrel0
      have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
        have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
            if x = yk then (dotI b (splitL x) : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitL_joinI]
      have hbz' : dotI b z' = dotI b p0 + k * (M : ℤ) * dotI b w := by
        unfold dotI z'
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      have hbz'R : (dotI b z' : ℝ) = (dotI b p0 : ℝ) + (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) := by
        exact_mod_cast hbz'
      have hR : (A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ)) = 0 := by
        rw [← hA, hsub]; nlinarith
      exact_mod_cast hR
    have hv1 := hvan b1 γ1 (Classical.choose hA1_int) hrel1 (hγ0 hz0).1 (Classical.choose_spec hA1_int)
    have hv2 := hvan b2 γ2 (Classical.choose hA2_int) hrel2 (hγ0 hz0).2 (Classical.choose_spec hA2_int)
    apply hΔ_ne
    linear_combination ((D : ℤ) * dotI b2 w) * hv1 - ((D : ℤ) * dotI b1 w) * hv2

/-- Theorem 5 (Step 7: Universal Arithmetic-Line Closure Theorem in All Dimensions d = r + m):
    Given p0 with (p0, 0) in Obs(X), nonzero direction w in Z^r, and a SliceLineCert
    for every projection slice z'' in Z covering conv(pi(X) union {0}) cap Z^m,
    setting M := prod_{z'' in Z} M_slice(z'') > 0 yields an ENTIRE BI-INFINITE ARITHMETIC LINE
    (p0 + k * M * w, 0) in Obs(X) for ALL k in Z! -/
theorem step7_arithmetic_line_closure {r m : ℕ}
    (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (hw : w ≠ 0)
    (hp0_obs : IsObserver X (joinI p0 0))
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      z'' ∈ Z)
    (certs : ∀ z'' ∈ Z, SliceLineCert X p0 w z'') :
    HasArithLine (ObsSet X) := by
  let M : ℕ := ∏ z'' ∈ Z.attach, (certs z''.1 z''.2).M_slice
  have hM_pos : 0 < M := Finset.prod_pos (fun z _ => (certs z.1 z.2).M_pos)
  have hM_dvd : ∀ z'' (hz : z'' ∈ Z), ((certs z'' hz).M_slice : ℤ) ∣ (M : ℤ) := by
    intro z'' hz
    exact_mod_cast Finset.dvd_prod_of_mem (fun x : { a // a ∈ Z } => (certs x.1 x.2).M_slice)
      (Finset.mem_attach Z ⟨z'', hz⟩)
  let v : IntPt (r + m) := joinI (smulI (M : ℤ) w) 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw
    funext i
    have hi : v (Fin.castAdd m i) = 0 := congrFun hv0 (Fin.castAdd m i)
    simp only [v, joinI, smulI, Fin.addCases_left] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast ne_of_gt hM_pos)
  refine ⟨joinI p0 0, v, hv_ne, fun k => ?_⟩
  have hline_eq : linePt (joinI p0 0) v k = joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 := by
    funext idx
    refine Fin.addCases (fun i => by simp [linePt, joinI, v, smulI])
      (fun j => by simp [linePt, joinI, v]) idx
  rw [hline_eq]
  -- Step 7a: Prove y_k := joinI (p0 + k*M*w) 0 lies outside X.
  have hyk_not_X : joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 ∉ X := by
    have h0Z : (0 : IntPt m) ∈ Z := by
      apply hZ_cover 0 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp
    exact (certs 0 h0Z).line_disjoint_X rfl M k
  refine ⟨hyk_not_X, fun z hz => ?_⟩
  rcases (inConvHull_insert_iff X _ hyk_not_X (coePt z)).mp hz with ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
  let z' : IntPt r := splitL z
  let z'' : IntPt m := splitR z
  have hproj : ∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ) := by
    intro j
    have hj := hcoord (Fin.natAdd r j)
    simp only [joinI, Fin.addCases_right, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add] at hj
    exact hj
  have hcoordL : ∀ i : Fin r,
      w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ) := by
    intro i
    have hi := hcoord (Fin.castAdd m i)
    simp only [joinI, Fin.addCases_left] at hi
    exact hi
  have hz''_mem : z'' ∈ Z := hZ_cover z'' w0 wt hw0 hwt hsum hproj
  let cert := certs z'' hz''_mem
  rcases cert.lam_mul_int M k z' w0 wt (hM_dvd z'' hz''_mem) hw0 hwt hsum hproj hcoordL with ⟨n, hn⟩
  -- Define shifted integer point z'_shift = z' - k * n * w in Z^r
  let z'_shift : IntPt r := fun i => z' i - k * n * w i
  let z_shift : IntPt (r + m) := joinI z'_shift z''
  -- Show z_shift in conv(X union {(p0, 0)}).
  have hz_shift_in : InConvHull ((insert (joinI p0 0) X).image coePt) (coePt z_shift) := by
    rw [inConvHull_insert_iff X (joinI p0 0) hp0_obs.1 (coePt z_shift)]
    refine ⟨w0, wt, hw0, hwt, hsum, fun idx => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [z_shift, joinI, Fin.addCases_left, coePt, z'_shift]
      have hi := hcoordL i
      push_cast at hi ⊢
      have hsum_eq : ∑ x ∈ X, wt x * (x (Fin.castAdd m i) : ℝ) = ∑ x ∈ X, wt x * (splitL x i : ℝ) := rfl
      rw [hsum_eq]
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    · simp only [z_shift, joinI, Fin.addCases_right, coePt, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
      exact hproj j
  have hmem_shift := hp0_obs.2 z_shift hz_shift_in
  rcases Finset.mem_insert.mp hmem_shift with heq_p0 | hin_X
  · -- z_shift = joinI p0 0 => z'' = 0 and z'_shift = p0 => w0 = 1 => n = M => z = y_k!
    have hz''0 : z'' = 0 := by
      have h := congrArg splitR heq_p0
      simpa [z_shift, splitR_joinI] using h
    have hz'p0 : z'_shift = p0 := by
      have h := congrArg splitL heq_p0
      simpa [z_shift, splitL_joinI] using h
    have hcoord_p0 : ∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (p0 i : ℝ) := by
      intro i
      have hi := hcoordL i
      have hp0i : z' i - k * n * w i = p0 i := congrFun hz'p0 i
      have hp0iR : (z' i : ℝ) - (k : ℝ) * (n : ℝ) * (w i : ℝ) = (p0 i : ℝ) := by exact_mod_cast hp0i
      push_cast at hi
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    have hw0_1 : w0 = 1 := cert.one_on_p0 hz''0 w0 wt hw0 hwt hsum (by simpa [hz''0] using hproj) hcoord_p0
    have hnM : n = (M : ℤ) := by
      rw [hw0_1, mul_one] at hn
      exact_mod_cast hn.symm
    have hz_eq : z = joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 := by
      rw [← joinI_split z]
      have hz'eq : z' = fun i => p0 i + k * ((M : ℤ) * w i) := by
        funext i
        have hp0i : z' i - k * n * w i = p0 i := congrFun hz'p0 i
        rw [hnM] at hp0i
        linarith
      change joinI z' z'' = _
      rw [hz'eq, hz''0]
    rw [hz_eq]
    exact Finset.mem_insert_self _ _
  · -- z_shift in X => w0 = 0 => n = 0 => z = z_shift in X!
    have hcoord_shift : ∀ i : Fin r,
        w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z'_shift i : ℝ) := by
      intro i
      have hi := hcoordL i
      push_cast [z'_shift] at hi ⊢
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    have hw0_0 : w0 = 0 := cert.zero_on_X z'_shift w0 wt hin_X hw0 hwt hsum hproj hcoord_shift
    have hn0 : n = 0 := by
      rw [hw0_0, mul_zero] at hn
      exact_mod_cast hn.symm
    have hz_eq : z = z_shift := by
      rw [← joinI_split z]
      change joinI z' z'' = joinI z'_shift z''
      congr 1
      funext i
      simp [z'_shift, hn0]
    rw [hz_eq]
    exact Finset.mem_insert_of_mem hin_X

end AHSQ22
