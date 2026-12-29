module

public import Q22H_Ray

@[expose] public section


/-!
# Theorems 1.1–1.3 of the paper: the formalized statements

* `ahs_q22_theorem_1_1` (in `Q22H_Cert`): infinite ↔ arithmetic line ↔ arithmetic ray.
* `ahs_q22_ray_test`: for an arbitrary ray `p₀ + ℤ_{≥0} v` (`v ≠ 0`) there is a unimodular map
  normalizing it to `p₀' + k M e₁`, and the ray lies in `Obs(X)` iff the checks of
  Algorithm 4.1 (step 1, step 3, step 4) succeed for the normalized data.
* `ahs_q22_dovetail`: the two certificates searched by the two procedures in the proof of
  Theorem 1.3 — a finite set of observers whose cones cover `ℤ^d \ X`, and an arithmetic ray of
  observers — exist in complementary cases; a covering set of observers equals `Obs(X)`; and
  observers not yet found are never covered (`obs_outside_cones`).
-/

namespace AHSQ22

open scoped BigOperators

/-- Every nonzero integer vector is carried by a unimodular matrix to `M e_{i₀}` with `M > 0`. -/
lemma exists_unimod_mulVec_single {d : ℕ} (v : IntPt d) (hv : v ≠ 0) (i0 : Fin d) :
    ∃ (U Uinv : Matrix (Fin d) (Fin d) ℤ) (M : ℕ), 0 < M ∧ U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U.mulVec v = Pi.single i0 (M : ℤ) := by
  cases d with
  | zero => exact i0.elim0
  | succ n =>
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ v rfl hv
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).transpose
  let Ai : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).transpose
  have h1 : A * Ai = 1 := by
    simp only [A, Ai]
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : Ai * A = 1 := by
    simp only [A, Ai]
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hAv : A.mulVec v = Pi.single (Fin.last n) g := by
    simp only [A]
    rw [Matrix.mulVec_transpose, hV]
  let σ := Equiv.swap i0 (Fin.last n)
  let B := A.submatrix σ id
  let Bi := Ai.submatrix id σ
  have hB1 : B * Bi = 1 := by
    have e := Matrix.submatrix_mul A Ai σ id σ Function.bijective_id
    rw [h1, Matrix.submatrix_one_equiv] at e
    exact e.symm
  have hB2 : Bi * B = 1 := by
    have e := Matrix.submatrix_mul Ai A id σ id σ.bijective
    rw [h2, Matrix.submatrix_id_id] at e
    exact e.symm
  have hBv : B.mulVec v = Pi.single i0 g := by
    funext i
    have e := congrFun hAv (σ i)
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
    rw [e]
    by_cases hi : i = i0
    · subst hi
      simp [σ, Equiv.swap_apply_left]
    · have hσ : σ i ≠ Fin.last n := by
        intro h
        apply hi
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact h
      rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hi]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · refine ⟨-B, -Bi, (-g).toNat, by omega, by rw [neg_mul_neg, hB1], by rw [neg_mul_neg, hB2], ?_⟩
    rw [Matrix.neg_mulVec, hBv, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -g), Pi.single_neg]
  · exact ⟨B, Bi, g.toNat, by omega, hB1, hB2, by rw [hBv, Int.toNat_of_nonneg hpos.le]⟩

lemma natAdd_ne_head {m : ℕ} (j : Fin m) :
    Fin.natAdd 1 j ≠ Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1) := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- Normalization of a ray: a unimodular map carries `p₀ + k v` to `p₀' + k M e₁`. -/
theorem ray_normalize {m : ℕ} (p0 v : IntPt (1 + m)) (hv : v ≠ 0) :
    ∃ (T : UnimodularAffine (1 + m)) (M : ℕ), 0 < M ∧ ∀ k : ℕ,
      T.applyI (linePt p0 v k) = rayPt (headI (T.applyI p0)) M (tailI (T.applyI p0)) k := by
  obtain ⟨U, Ui, M, hM, h1, h2, hU⟩ :=
    exists_unimod_mulVec_single v hv (Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1))
  let T : UnimodularAffine (1 + m) := ⟨U, Ui, 0, h1, h2⟩
  refine ⟨T, M, hM, fun k => ?_⟩
  have hlin : ∀ i, T.applyI (linePt p0 v k) i =
      T.applyI p0 i + (k : ℤ) *
        (Pi.single (Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1)) (M : ℤ) : IntPt (1 + m)) i := by
    intro i
    have e := congrFun hU i
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [UnimodularAffine.applyI, linePt, T, Pi.zero_apply, add_zero]
    rw [← e, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← consI_head_tail (T.applyI (linePt p0 v k))]
  unfold rayPt
  congr 1
  · unfold headI
    rw [hlin, Pi.single_eq_same]
  · funext j
    unfold tailI
    rw [hlin, Pi.single_eq_of_ne (natAdd_ne_head j), mul_zero, add_zero]

lemma rayPt_eq_iff {m : ℕ} (a0 : ℤ) (M : ℕ) (c : IntPt m) (k : ℕ) (x : IntPt (1 + m)) :
    rayPt a0 M c k = x ↔ headI x = a0 + k * M ∧ tailI x = c := by
  constructor
  · rintro rfl
    exact ⟨headI_consI _ _, tailI_consI _ _⟩
  · rintro ⟨h1, h2⟩
    rw [← consI_head_tail x, h1, h2]
    rfl

/-- Step 1 of Algorithm 4.1: the ray avoids `X` iff no point of `X` lies on it. -/
lemma ray_avoids_iff {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hM : 0 < M) :
    (∀ k : ℕ, rayPt a0 M c k ∉ X) ↔
      ∀ x ∈ X, ¬ (tailI x = c ∧ a0 ≤ headI x ∧ (M : ℤ) ∣ headI x - a0) := by
  constructor
  · rintro h x hx ⟨hc, hle, t, ht⟩
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have ht0 : 0 ≤ t := by
      by_contra hneg
      push Not at hneg
      nlinarith
    apply h t.toNat
    have hx' : rayPt a0 M c t.toNat = x := by
      rw [rayPt_eq_iff]
      refine ⟨?_, hc⟩
      rw [Int.toNat_of_nonneg ht0]
      linarith
    rw [hx']
    exact hx
  · rintro h k hk
    obtain ⟨h1, h2⟩ := (rayPt_eq_iff a0 M c k _).1 rfl
    refine h _ hk ⟨h2, ?_, ⟨k, ?_⟩⟩
    · rw [h1]
      have : (0 : ℤ) ≤ (k : ℤ) * M := by positivity
      linarith
    · rw [h1]
      ring

/-- The checks of Algorithm 4.1 for normalized data `p₀ = (a₀, c)`, `v = M e₁`:
step 1 (the ray avoids `X`), step 3 (`w₀` constant on every `Λ(z'')`), and step 4 (the fixed
and moving fiber checks for the rational optima `λ₀`, `L`, `U` on a finite set `Z`). -/
def RayChecks {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m) : Prop :=
  (∀ x ∈ X, ¬ (tailI x = c ∧ a0 ≤ headI x ∧ (M : ℤ) ∣ headI x - a0)) ∧
  (∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 → w1 = w2) ∧
  ∃ (Z : Finset (IntPt m)) (_ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
    (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
    ∀ z'' (hz : z'' ∈ Z),
      if (specs z'' hz).lam0 = 0 then
        FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
      else if z'' = c then
        (specs z'' hz).lam0 = 1
      else
        MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U

theorem normalized_ray_iff {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hM : 0 < M) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔ RayChecks X a0 M c := by
  constructor
  · intro hall
    have hnot : ∀ k, rayPt a0 M c k ∉ X := fun k => (hall k).1
    exact ⟨(ray_avoids_iff X a0 M c hM).1 hnot, (ray_test_iff X c a0 M hM hnot).1 hall⟩
  · rintro ⟨h1, h2⟩
    exact (ray_test_iff X c a0 M hM ((ray_avoids_iff X a0 M c hM).2 h1)).2 h2

/-- **Theorem 1.2** (all dimensions, arbitrary ray, no hypotheses). -/
theorem ahs_q22_ray_test {m : ℕ} (X : Finset (IntPt (1 + m))) (p0 v : IntPt (1 + m))
    (hv : v ≠ 0) :
    ∃ (T : UnimodularAffine (1 + m)) (M : ℕ), 0 < M ∧
      ((∀ k : ℕ, IsObserver X (linePt p0 v k)) ↔
        RayChecks (X.image T.applyI) (headI (T.applyI p0)) M (tailI (T.applyI p0))) := by
  obtain ⟨T, M, hM, hT⟩ := ray_normalize p0 v hv
  refine ⟨T, M, hM, ?_⟩
  rw [← normalized_ray_iff _ _ _ _ hM]
  exact forall_congr' fun k => by rw [T.isObserver_iff_map X, hT k]

variable {d : ℕ}

/-- Invariant of Procedure 1: an observer not yet listed is not covered by the cones of the
listed observers, so `ℤ^d \ S` stays nonempty while observers remain. -/
lemma obs_outside_cones (X : Finset (IntPt d)) (O : Finset (IntPt d))
    (hO : ∀ q ∈ O, IsObserver X q) (y : IntPt d) (hy : IsObserver X y) (hyO : y ∉ O) :
    y ∉ X ∧ ∀ q ∈ O, ¬ InObsCone X q y :=
  ⟨hy.1, fun q hq hc => not_isObserver_of_inObsCone (hO q hq).1
    (fun h : q = y => hyO (h ▸ hq)) hc hy⟩

/-- A covering set of observers is the whole observer set. -/
lemma obs_eq_of_cover (X : Finset (IntPt d)) (O : Finset (IntPt d))
    (hO : ∀ q ∈ O, IsObserver X q) (hcov : ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) :
    ObsSet X = ↑O := by
  ext y
  constructor
  · intro hy
    have hy' : IsObserver X y := hy
    by_contra hyO
    rcases hcov y with hyX | ⟨q, hq, hc⟩
    · exact hy'.1 hyX
    · exact (obs_outside_cones X O hO y hy' hyO).2 q hq hc
  · intro hy
    exact hO y hy

/-- **Theorem 1.3, mathematical content.**  For lattice-convex `X`, exactly one of the two
certificates searched in the proof of Theorem 1.3 exists: a finite set of observers whose
cones cover `ℤ^d \ X` (and then it equals `Obs(X)`), or an arithmetic ray of observers
(and then `Obs(X)` is infinite). -/
theorem ahs_q22_dovetail (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
        ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) ↔
      ¬ ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) ∧
    (∀ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) →
        (∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) → ObsSet X = ↑O) ∧
    ((∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) ↔ (ObsSet X).Infinite) := by
  obtain ⟨hfin, hinf⟩ := ahs_q22_certificates X hX
  refine ⟨?_, fun O hO hcov => obs_eq_of_cover X O hO hcov, hinf.symm⟩
  rw [← hfin, ← hinf, Set.not_infinite]

end AHSQ22
