module

public import Q22K_Simplex
public import Q22K_Mink
public import Q22F_Unimod

@[expose] public section


/-!
# Khinchin's flatness theorem (in the form `KhinchinFlatness`)

Induction on the dimension.  Let `S ⊆ ℝ^(n+1)` be finite with no integer point in the
interior of its convex hull, and let `f` be a simplex of maximal `|det|` with vertices in `S`.

* `det = 0`: `S` lies in a hyperplane `a·(x - x₀) = 0`; Minkowski's linear forms theorem gives
  an integer `u ≠ 0` close to the line `ℝ a`, and then the width of `S` along `u` is at most `2`.
* `0 < |det| ≤ N^(n+1)`: Minkowski applied to `Mᵀ` gives `u ≠ 0` with `‖Mᵀ u‖∞ ≤ N + 1`;
  since every point of `S` has barycentric coordinates in `[-1, 1]`, the width is bounded.
* `|det| > N^(n+1)`: Minkowski applied to `M⁻¹` gives a lattice vector `ℓ ≠ 0` that is short in
  barycentric coordinates.  A unimodular matrix `V` sends `ℓ` to `g e_last`.  Projecting a small
  cross-polytope around the barycentre along `ℓ` gives a lattice-free set in `ℝ^n` (a lattice
  point in the projection would lift, along `ℓ`, to an interior lattice point of `conv S`), and the
  induction hypothesis gives a direction `u' ⊥ ℓ`, which bounds `‖Mᵀ u‖∞` for `u = V u'`.

Here `N = (n+1)(n+2)`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### Widths -/

lemma polyWidth_le_of_near {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) (u : IntPt d)
    (c B : ℝ) (h : ∀ x ∈ S, |dotIR u x - c| ≤ B) : polyWidth S hS u ≤ 2 * B := by
  unfold polyWidth
  have h1 : S.sup' hS (dotIR u) ≤ c + B :=
    Finset.sup'_le hS _ fun x hx => by linarith [(abs_le.1 (h x hx)).2]
  have h2 : c - B ≤ S.inf' hS (dotIR u) :=
    Finset.le_inf' hS _ fun x hx => by linarith [(abs_le.1 (h x hx)).1]
  linarith

lemma sub_le_polyWidth {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) (u : IntPt d)
    {x y : RealPt d} (hx : x ∈ S) (hy : y ∈ S) : dotIR u x - dotIR u y ≤ polyWidth S hS u := by
  unfold polyWidth
  have h1 : dotIR u x ≤ S.sup' hS (dotIR u) := Finset.le_sup' (dotIR u) hx
  have h2 : S.inf' hS (dotIR u) ≤ dotIR u y := Finset.inf'_le (dotIR u) hy
  linarith

lemma dotIR_affine {d : ℕ} (u : IntPt d) (p : RealPt d) (M : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin d → ℝ) :
    dotIR u (fun i => p i + M.mulVec μ i) = dotIR u p + ∑ l, Matrix.vecMul (coePt u) M l * μ l := by
  simp only [dotIR, Matrix.mulVec, Matrix.vecMul, dotProduct, coePt, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### Dimension `0` -/

lemma flat_zero : KhinchinFlatness 0 0 := by
  refine ⟨le_refl 0, fun S hS hfree => ?_⟩
  exfalso
  obtain ⟨x0, hx0⟩ := hS
  apply hfree 0
  refine ⟨1, one_pos, fun y _ => ?_⟩
  refine ⟨fun x => if x = x0 then 1 else 0, ?_, ?_, fun i => i.elim0⟩
  · intro x _
    show (0 : ℝ) ≤ if x = x0 then 1 else 0
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq', hx0]

/-! ### The degenerate case -/

lemma det_updateCol_one {d : ℕ} (k : Fin d) (v : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v).det = v k := by
  rw [← Matrix.cramer_apply, Matrix.cramer_one]
  simp

lemma updateCol_one_mulVec {d : ℕ} (k : Fin d) (v u : Fin d → ℝ) (i : Fin d) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v).mulVec u i =
      (if i = k then 0 else u i) + v i * u k := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  by_cases hi : i = k
  · subst hi
    have hs : ∀ j, (if j = i then v i else (if i = j then (1 : ℝ) else 0)) * u j =
        (if j = i then v i * u j else 0) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_ite_eq']
    simp
  · have hs : ∀ j, (if j = k then v i else (if i = j then (1 : ℝ) else 0)) * u j =
        (if j = k then v i * u j else 0) + (if j = i then u j else 0) := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp [Ne.symm hi]
      · by_cases hji : j = i
        · subst hji; simp [hj]
        · simp [hj, hji, Ne.symm hji]
    rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp [hi]
    ring

lemma degenerate_width {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) {x0 a : RealPt d}
    (ha : a ≠ 0) (hplane : ∀ x ∈ S, ∑ i, a i * (x i - x0 i) = 0) :
    ∃ u : IntPt d, u ≠ 0 ∧ polyWidth S hS u ≤ 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  set D0 : ℝ := ∑ x ∈ S, ∑ i, |x i - x0 i| + 1 with hD0
  have hD0pos : 0 < D0 := by positivity
  set ε : ℝ := 1 / D0 with hε
  have hεpos : 0 < ε := by positivity
  let v : Fin d → ℝ := fun i => if i = k then 1 else -(a i / a k)
  let A := (1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v
  have hA : A.det = 1 := by simp [A, det_updateCol_one, v]
  let c : Fin d → ℝ := fun i => ε * (if i = k then 2 / ε ^ d else 1)
  have hc : ∀ i, 0 < c i := fun i => by
    simp only [c]
    split_ifs <;> positivity
  have hprod : ∏ i, c i = 2 := by
    simp only [c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  obtain ⟨u, hu0, hub⟩ :=
    minkowski_linear_forms A (by rw [hA]; norm_num) c hc (by rw [hA, hprod]; norm_num)
  refine ⟨u, hu0, ?_⟩
  have hw := polyWidth_le_of_near S hS u (dotIR u x0) 1 ?_
  · linarith
  intro x hx
  have he : ∀ i, i ≠ k → |(u i : ℝ) - a i / a k * u k| ≤ ε := by
    intro i hi
    have h1 := hub i
    simp only [A] at h1
    rw [updateCol_one_mulVec] at h1
    simp only [v, c, hi, ↓reduceIte, mul_one] at h1
    calc |(u i : ℝ) - a i / a k * u k| = |(u i : ℝ) + -(a i / a k) * u k| := by
          congr 1; ring
      _ ≤ ε := h1
  have hid : dotIR u x - dotIR u x0 = ∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i) := by
    have hp := hplane x hx
    have h2 : ∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i) =
        ∑ i, (u i : ℝ) * (x i - x0 i) - (u k / a k) * ∑ i, a i * (x i - x0 i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [h2, hp, mul_zero, sub_zero]
    unfold dotIR
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hid]
  have hxD : ∑ i, |x i - x0 i| ≤ D0 := by
    have := Finset.single_le_sum (f := fun x : RealPt d => ∑ i, |x i - x0 i|)
      (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hx
    linarith
  calc |∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i)|
      ≤ ∑ i, |((u i : ℝ) - a i / a k * u k) * (x i - x0 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * |x i - x0 i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        by_cases hi : i = k
        · subst hi
          rw [div_self hk, one_mul, sub_self, abs_zero, zero_mul]
          positivity
        · exact mul_le_mul_of_nonneg_right (he i hi) (abs_nonneg _)
    _ = ε * ∑ i, |x i - x0 i| := by rw [Finset.mul_sum]
    _ ≤ ε * D0 := mul_le_mul_of_nonneg_left hxD hεpos.le
    _ = 1 := by rw [hε]; field_simp

/-! ### Projection along a unimodular matrix -/

section unimodProj

variable {n : ℕ} (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ)

/-- The first `n` coordinates of `x V`. -/
def piV (x : RealPt (n + 1)) : RealPt n :=
  fun j => ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j.castSucc : ℝ) * x i

/-- The last coordinate of `x V`. -/
def lastV (x : RealPt (n + 1)) : ℝ :=
  ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i (Fin.last n) : ℝ) * x i

/-- `V (u', 0)`. -/
def liftV (u' : IntPt n) : IntPt (n + 1) :=
  fun i => ∑ j, (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j.castSucc * u' j

/-- `piV` as a linear map. -/
def piVL : RealPt (n + 1) →ₗ[ℝ] RealPt n where
  toFun := piV V
  map_add' x y := by
    ext j
    simp [piV, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    ext j
    simp only [piV, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma lastV_add_smul (x w : RealPt (n + 1)) (t : ℝ) :
    lastV V (fun i => x i + t * w i) = lastV V x + t * lastV V w := by
  simp only [lastV, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dotIR_liftV (u' : IntPt n) (x : RealPt (n + 1)) :
    dotIR (liftV V u') x = dotIR u' (piV V x) := by
  simp only [dotIR, liftV, piV, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma liftV_ne_zero {u' : IntPt n} (hu : u' ≠ 0) : liftV V u' ≠ 0 := by
  intro h0
  apply hu
  let s : Fin (n + 1) → ℤ := Fin.snoc u' 0
  have hVs : (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec s = 0 := by
    ext i
    have := congrFun h0 i
    simp only [liftV, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, s, Fin.snoc_castSucc,
      Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply]
    exact this
  have hs : s = 0 := by
    have := congrArg
      (fun w => ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec w) hVs
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  ext j
  have := congrFun hs j.castSucc
  simpa [s] using this

lemma piV_of_vecMul {ℓ : IntPt (n + 1)} {g : ℤ}
    (hV : Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = Pi.single (Fin.last n) g) :
    piV V (coePt ℓ) = 0 ∧ lastV V (coePt ℓ) = g := by
  have key : ∀ j, ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j : ℝ) * (ℓ i : ℝ) =
      ((Pi.single (Fin.last n) g : Fin (n + 1) → ℤ) j : ℝ) := by
    intro j
    rw [← hV]
    simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · ext j
    simp only [piV, coePt, Pi.zero_apply]
    rw [key j.castSucc]
    simp [(Fin.castSucc_lt_last j).ne]
  · simp only [lastV, coePt]
    rw [key]
    simp

lemma exists_int_of_piV {y : RealPt (n + 1)} {z : IntPt n} {k : ℤ}
    (hz : piV V y = coePt z) (hk : lastV V y = k) : ∃ zz : IntPt (n + 1), coePt zz = y := by
  classical
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
  let s : Fin (n + 1) → ℤ := Fin.snoc z k
  refine ⟨fun i => ∑ j, s j * W j i, ?_⟩
  have hs : ∀ j, ∑ l, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * y l = (s j : ℝ) := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [s, lastV] using hk
    · have := congrFun hz j'
      simpa [s, piV, coePt] using this
  have hVW : ∀ l i, ∑ j, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * (W j i : ℝ) =
      if l = i then 1 else 0 := by
    intro l i
    have := congrFun (congrFun (Units.mul_inv V) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    have h2 := congrArg (fun t : ℤ => (t : ℝ)) this
    simp only [Int.cast_sum, Int.cast_mul] at h2
    rw [h2]
    split_ifs <;> simp
  ext i
  simp only [coePt, Int.cast_sum, Int.cast_mul]
  calc ∑ j, (s j : ℝ) * (W j i : ℝ)
      = ∑ j, (∑ l, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * y l) * (W j i : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [hs j]
    _ = ∑ l, y l * ∑ j, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * (W j i : ℝ) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = y i := by simp [hVW]

end unimodProj

/-! ### The case of a large maximal simplex -/

lemma large_case {n : ℕ} {F : ℝ} (hF : KhinchinFlatness n F) (S : Finset (RealPt (n + 1)))
    (hfree : ∀ z : IntPt (n + 1), ¬ InOpenConv S (coePt z))
    (f : Fin (n + 1 + 1) → RealPt (n + 1)) (hf : ∀ i, f i ∈ S) (hdet : (simpM f).det ≠ 0)
    (hbig : (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ (n + 1) < |(simpM f).det|) :
    ∃ u : IntPt (n + 1), u ≠ 0 ∧
      ∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * F := by
  classical
  set Nr : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) with hNr
  have hNrpos : 0 < Nr := by positivity
  set M := simpM f with hM
  set Minv := M⁻¹ with hMinv
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have hMinvM : Minv * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hMMinv : M * Minv = 1 := Matrix.mul_nonsing_inv M hunit
  have hdetinv : Minv.det = (M.det)⁻¹ := by
    rw [hMinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  set β : ℝ := 1 / ((n : ℝ) + 2) with hβ
  set δ : ℝ := 1 / Nr with hδ
  set ρ : ℝ := δ / 4 with hρ
  have hρpos : 0 < ρ := by positivity
  -- Step 1: a lattice vector that is short in barycentric coordinates.
  obtain ⟨ℓ, hℓ0, hℓ⟩ := minkowski_linear_forms Minv (by rw [hdetinv]; exact inv_ne_zero hdet)
    (fun _ => 1 / Nr) (fun _ => by positivity) (by
      rw [hdetinv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_inv, one_div_pow,
        one_div]
      exact (inv_lt_inv₀ (abs_pos.2 hdet) (pow_pos hNrpos _)).2 hbig)
  -- Step 2: a unimodular `V` with `ℓ V = g e_last`.
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ ℓ rfl hℓ0
  obtain ⟨hπℓ, hlastℓ⟩ := piV_of_vecMul V hV
  -- Barycentric coordinates.
  let lamOf : RealPt (n + 1) → (Fin (n + 1) → ℝ) := fun x => Minv.mulVec (fun i => x i - f 0 i)
  let φ : (Fin (n + 1) → ℝ) → RealPt (n + 1) := fun μ i => f 0 i + M.mulVec μ i
  have hlamφ : ∀ μ, lamOf (φ μ) = μ := by
    intro μ
    simp only [lamOf, φ, add_sub_cancel_left]
    rw [show (fun i => M.mulVec μ i) = M.mulVec μ from rfl, Matrix.mulVec_mulVec, hMinvM,
      Matrix.one_mulVec]
  have hφlam : ∀ x, φ (lamOf x) = x := by
    intro x
    ext i
    simp only [φ, lamOf]
    rw [Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
    ring
  -- Step 3: a small cross-polytope around the barycentre, and its projection.
  let μQ : Fin (n + 1) × Bool → Fin (n + 1) → ℝ :=
    fun p j => β + (if j = p.1 then (if p.2 then ρ else -ρ) else 0)
  let SQ : Finset (RealPt (n + 1)) := Finset.univ.image fun p => φ (μQ p)
  let S' : Finset (RealPt n) := SQ.image (piV V)
  have hS' : S'.Nonempty := (Finset.univ_nonempty.image _).image _
  -- Step 4: the projection is lattice-free.
  have hfree' : ∀ z : IntPt n, ¬ InOpenConv S' (coePt z) := by
    intro z hz
    have hz' := (inConvHull_iff_mem_convexHull _ _).1 (inConvHull_of_inOpenConv hz)
    rw [Finset.coe_image, show (piV V) = ⇑(piVL V) from rfl, ← LinearMap.image_convexHull] at hz'
    obtain ⟨x, hxQ, hxz⟩ := hz'
    have hsub : (SQ : Set (RealPt (n + 1))) ⊆ {x | ∀ j, |lamOf x j - β| ≤ ρ} := by
      intro x hx
      simp only [SQ, Finset.coe_image, Set.mem_image, Finset.coe_univ, Set.mem_univ,
        true_and] at hx
      obtain ⟨p, rfl⟩ := hx
      intro j
      rw [hlamφ]
      simp only [μQ, add_sub_cancel_left]
      split_ifs <;> simp [abs_of_pos hρpos, hρpos.le]
    have hconv : Convex ℝ {x : RealPt (n + 1) | ∀ j, |lamOf x j - β| ≤ ρ} := by
      intro x hx y hy a b ha hb hab j
      have hv : (fun i => (a • x + b • y) i - f 0 i) =
          a • (fun i => x i - f 0 i) + b • (fun i => y i - f 0 i) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (f 0 i) * hab
      have hlin : lamOf (a • x + b • y) j - β = a * (lamOf x j - β) + b * (lamOf y j - β) := by
        simp only [lamOf]
        rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination β * hab
      rw [hlin]
      calc |a * (lamOf x j - β) + b * (lamOf y j - β)|
          ≤ |a * (lamOf x j - β)| + |b * (lamOf y j - β)| := abs_add_le _ _
        _ = a * |lamOf x j - β| + b * |lamOf y j - β| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ + b * ρ := by gcongr; exacts [hx j, hy j]
        _ = ρ := by rw [← add_mul, hab, one_mul]
    have hxbox : ∀ j, |lamOf x j - β| ≤ ρ := convexHull_min hsub hconv hxQ
    -- Move along `ℓ` to a lattice point.
    set s := lastV V x with hs
    set kk : ℤ := round s with hkk
    set t : ℝ := ((kk : ℝ) - s) / g with ht
    have hgR : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg
    have hgR0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg
    have htb : |t| ≤ 1 / 2 := by
      have h1 : |(kk : ℝ) - s| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round s
      rw [ht, abs_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg ((kk : ℝ) - s)]
    let y : RealPt (n + 1) := fun i => x i + t * (ℓ i : ℝ)
    have hyv : y = x + t • coePt ℓ := by
      ext i
      simp [y, coePt]
    have hpy : piV V y = coePt z := by
      rw [hyv]
      change piVL V (x + t • coePt ℓ) = _
      rw [map_add, map_smul]
      change piV V x + t • piV V (coePt ℓ) = _
      rw [hπℓ, smul_zero, add_zero]
      exact hxz
    have hly : lastV V y = kk := by
      have h1 : lastV V y = lastV V x + t * lastV V (coePt ℓ) := lastV_add_smul V x (coePt ℓ) t
      rw [h1, hlastℓ, ht, div_mul_cancel₀ _ hgR0]
      ring
    obtain ⟨zz, hzz⟩ := exists_int_of_piV V hpy hly
    apply hfree zz
    rw [hzz]
    -- `y` is an interior point of the maximal simplex.
    have hly' : ∀ j, |lamOf y j - β| ≤ ρ + 1 / (2 * Nr) := by
      intro j
      have hlin : lamOf y = lamOf x + t • Minv.mulVec (coePt ℓ) := by
        simp only [lamOf, y]
        rw [show (fun i => x i + t * (ℓ i : ℝ) - f 0 i) = (fun i => x i - f 0 i) + t • coePt ℓ
          from by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coePt]; ring]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hlin]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hxbox j
      have h2 : |Minv.mulVec (coePt ℓ) j| ≤ 1 / Nr := hℓ j
      calc |lamOf x j + t * Minv.mulVec (coePt ℓ) j - β|
          = |(lamOf x j - β) + t * Minv.mulVec (coePt ℓ) j| := by congr 1; ring
        _ ≤ |lamOf x j - β| + |t| * |Minv.mulVec (coePt ℓ) j| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ρ + (1 / 2) * (1 / Nr) := by gcongr
        _ = ρ + 1 / (2 * Nr) := by rw [one_div_mul_one_div]
    set Bm : ℝ := ∑ j, ∑ i, |Minv j i| with hBm
    have hBm0 : 0 ≤ Bm := by positivity
    refine ⟨ρ / (Bm + 1), by positivity, fun y' hy' => ?_⟩
    rw [inConvHull_iff_mem_convexHull]
    have hdiff : ∀ j, |lamOf y' j - lamOf y j| < ρ := by
      intro j
      have hexp : lamOf y' j - lamOf y j = ∑ i, Minv j i * (y' i - y i) := by
        simp only [lamOf, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp]
      have hrow : ∑ i, |Minv j i| ≤ Bm :=
        Finset.single_le_sum (f := fun j => ∑ i, |Minv j i|)
          (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)
      calc |∑ i, Minv j i * (y' i - y i)| ≤ ∑ i, |Minv j i * (y' i - y i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |Minv j i| * |y' i - y i| := by simp only [abs_mul]
        _ ≤ ∑ i, |Minv j i| * (ρ / (Bm + 1)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy' i).le (abs_nonneg _)
        _ = (∑ i, |Minv j i|) * (ρ / (Bm + 1)) := by rw [Finset.sum_mul]
        _ ≤ Bm * (ρ / (Bm + 1)) := by gcongr
        _ < ρ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have hδeq : ρ + (ρ + 1 / (2 * Nr)) = δ := by
      rw [hρ, hδ]
      field_simp
      ring
    have hbd : ∀ j, |lamOf y' j - β| ≤ δ := by
      intro j
      have h1 := hdiff j
      have h2 := hly' j
      have h3 : |lamOf y' j - β| ≤ |lamOf y' j - lamOf y j| + |lamOf y j - β| := by
        rw [show lamOf y' j - β = (lamOf y' j - lamOf y j) + (lamOf y j - β) by ring]
        exact abs_add_le _ _
      linarith
    have hβδ : δ ≤ β := by
      rw [hδ, hβ, hNr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h0 : ∀ j, 0 ≤ lamOf y' j := fun j => by linarith [(abs_le.1 (hbd j)).1]
    have h1 : ∑ j, lamOf y' j ≤ 1 := by
      calc ∑ j, lamOf y' j ≤ ∑ _j : Fin (n + 1), (β + δ) :=
            Finset.sum_le_sum fun j _ => by linarith [(abs_le.1 (hbd j)).2]
        _ = ((n : ℝ) + 1) * (β + δ) := by simp; ring
        _ = 1 := by
            rw [hβ, hδ, hNr]
            field_simp
            ring
    have hmem := mem_convexHull_of_bary S f hf (lamOf y') h0 h1
    convert hmem using 1
    exact (hφlam y').symm
  -- Step 5: the induction hypothesis in dimension `n`, lifted back.
  obtain ⟨u', hu'0, hu'w⟩ := hF.2 S' hS' hfree'
  refine ⟨liftV V u', liftV_ne_zero V hu'0, fun l => ?_⟩
  set u := liftV V u' with hu
  have hq : ∀ b : Bool, piV V (φ (μQ (l, b))) ∈ S' := fun b =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hw1 := sub_le_polyWidth S' hS' u' (hq true) (hq false)
  have hw2 := sub_le_polyWidth S' hS' u' (hq false) (hq true)
  rw [← dotIR_liftV, ← dotIR_liftV] at hw1 hw2
  simp only [φ] at hw1 hw2
  rw [dotIR_affine, dotIR_affine] at hw1 hw2
  have e1 : ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, true) k -
        ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, false) k =
      2 * ρ * Matrix.vecMul (coePt u) M l := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · simp [μQ]; ring
    · intro k _ hk
      simp [μQ, hk]
    · simp
  have e2 : ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, false) k -
        ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, true) k =
      -(2 * ρ) * Matrix.vecMul (coePt u) M l := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · simp [μQ]; ring
    · intro k _ hk
      simp [μQ, hk]
    · simp
  have hb1 : 2 * ρ * Matrix.vecMul (coePt u) M l ≤ F := by linarith
  have hb2 : -(2 * ρ) * Matrix.vecMul (coePt u) M l ≤ F := by linarith
  have hscale : 2 * ρ * (2 * Nr) = 1 := by
    rw [hρ, hδ]
    field_simp
    ring
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ### The induction step -/

theorem flat_succ {n : ℕ} {F : ℝ} (hF : KhinchinFlatness n F) :
    KhinchinFlatness (n + 1)
      (2 + 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2) + 1) +
        2 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * F)) := by
  classical
  have hF0 := hF.1
  set Nr : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) with hNr
  have hNrpos : 0 < Nr := by positivity
  have hA : 0 ≤ 2 * ((n : ℝ) + 1) * (Nr + 1) := by positivity
  have hB : 0 ≤ 2 * ((n : ℝ) + 1) * (2 * Nr * F) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hF0)
  refine ⟨by linarith, fun S hS hfree => ?_⟩
  obtain ⟨f, hf, hmax⟩ := exists_max_simplex S hS
  by_cases hdet : (simpM f).det = 0
  · have hall : ∀ g : Fin (n + 1 + 1) → RealPt (n + 1), (∀ i, g i ∈ S) → (simpM g).det = 0 := by
      intro g hg
      have := hmax g hg
      rw [hdet, abs_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    obtain ⟨a, ha, hplane⟩ := exists_normal_of_det_zero S (hf 0) hall
    obtain ⟨u, hu, hw⟩ := degenerate_width S hS ha hplane
    exact ⟨u, hu, by linarith⟩
  · have hgen : ∀ (u : IntPt (n + 1)) (W : ℝ),
        (∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ W) →
          polyWidth S hS u ≤ 2 * (((n : ℝ) + 1) * W) := by
      intro u W hW
      apply polyWidth_le_of_near S hS u (dotIR u (f 0))
      intro x hx
      obtain ⟨lam, hlam1, hlam⟩ := bary_bound hf hmax hdet hx
      have hx' : x = fun i => f 0 i + (simpM f).mulVec lam i := by
        ext i
        have := hlam i
        linarith
      rw [hx', dotIR_affine, add_sub_cancel_left]
      calc |∑ l, Matrix.vecMul (coePt u) (simpM f) l * lam l|
          ≤ ∑ l, |Matrix.vecMul (coePt u) (simpM f) l * lam l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin (n + 1), W := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]
            calc |Matrix.vecMul (coePt u) (simpM f) l| * |lam l| ≤ W * 1 := by
                  gcongr
                  · exact (abs_nonneg _).trans (hW l)
                  · exact hW l
                  · exact hlam1 l
              _ = W := mul_one W
        _ = ((n : ℝ) + 1) * W := by simp
    by_cases hbig : Nr ^ (n + 1) < |(simpM f).det|
    · obtain ⟨u, hu, hw⟩ := large_case hF S hfree f hf hdet hbig
      refine ⟨u, hu, (hgen u _ hw).trans ?_⟩
      have : 2 * (((n : ℝ) + 1) * (2 * Nr * F)) = 2 * ((n : ℝ) + 1) * (2 * Nr * F) := by ring
      linarith
    · push Not at hbig
      obtain ⟨u, hu, hw⟩ := minkowski_linear_forms (simpM f).transpose
        (by rwa [Matrix.det_transpose]) (fun _ => Nr + 1) (fun _ => by positivity) (by
          rw [Matrix.det_transpose, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt hbig
            (pow_lt_pow_left₀ (lt_add_one _) hNrpos.le (Nat.succ_ne_zero n)))
      have hw' : ∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ Nr + 1 := by
        intro l
        rw [← Matrix.mulVec_transpose]
        exact hw l
      refine ⟨u, hu, (hgen u _ hw').trans ?_⟩
      have : 2 * (((n : ℝ) + 1) * (Nr + 1)) = 2 * ((n : ℝ) + 1) * (Nr + 1) := by ring
      linarith

/-- **Khinchin's flatness theorem**, in every dimension. -/
theorem khinchin_flatness_all : ∀ n : ℕ, ∃ F, KhinchinFlatness n F := by
  intro n
  induction n with
  | zero => exact ⟨0, flat_zero⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨_, flat_succ hF⟩

theorem khinchin_flatness : ∀ r : ℕ, 0 < r → ∃ F, KhinchinFlatness r F :=
  fun r _ => khinchin_flatness_all r

end AHSQ22
