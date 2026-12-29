module

public import Q22F_Basic

@[expose] public section


/-!
# Reduction to the minimal-subspace normal form

If `Obs(X)` is infinite, choose the least `r` such that some unimodular affine image of `X`
has infinitely many observers in `ℤ^r × {0}`.  In that normal form, `Omega` is infinite and
the minimality property `HMin` holds (otherwise an integral hyperplane could be moved onto
`ℤ^(r-1) × {0}` by a unimodular map, contradicting minimality).  The black-box `core`
then yields an arithmetic line, which is transported back to `X`.

Main result: `hasArithLine_of_core`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### 1. Euclidean reduction of an integer row vector -/

/-- Right multiplication by `transvection src dst t` adds `t * ℓ src` to the `dst` entry. -/
lemma vecMul_transvection {n : ℕ} (ℓ : Fin n → ℤ) (src dst : Fin n) (t : ℤ) (b : Fin n) :
    Matrix.vecMul ℓ (Matrix.transvection src dst t) b = ℓ b + if b = dst then t * ℓ src else 0 := by
  simp only [Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
  congr 1
  simp only [Matrix.vecMul, dotProduct, Matrix.single_apply]
  by_cases hb : b = dst
  · subst hb
    simp [mul_comm]
  · have hb' : ¬ dst = b := fun h => hb h.symm
    simp [hb, hb']

/-- The transvection `src → dst` (with `src ≠ dst`) as a unit of the matrix ring. -/
def shearUnit {n : ℕ} (src dst : Fin n) (h : src ≠ dst) (t : ℤ) :
    (Matrix (Fin n) (Fin n) ℤ)ˣ where
  val := Matrix.transvection src dst t
  inv := Matrix.transvection src dst (-t)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same src dst h, add_neg_cancel,
      Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same src dst h, neg_add_cancel,
      Matrix.transvection_zero]

lemma shearUnit_val {n : ℕ} (src dst : Fin n) (h : src ≠ dst) (t : ℤ) :
    ((shearUnit src dst h t : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.transvection src dst t := rfl

/-- Euclid's algorithm by column operations: every nonzero `ℓ ∈ ℤ^(n+1)` is carried by an
invertible integer matrix to `g • e_last` with `g ≠ 0`.  Strong induction on `∑ |ℓ i|`. -/
lemma exists_unit_vecMul_eq_single (n : ℕ) (N : ℕ) :
    ∀ ℓ : Fin (n + 1) → ℤ, ∑ i, (ℓ i).natAbs = N → ℓ ≠ 0 →
      ∃ (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) (g : ℤ), g ≠ 0 ∧
        Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
          Pi.single (Fin.last n) g := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ℓ hN hℓ
  by_cases hA : ∃ i j, i ≠ j ∧ ℓ i ≠ 0 ∧ ℓ j ≠ 0
  · -- two nonzero entries: subtract the smaller from the larger
    have key : ∀ i j : Fin (n + 1), i ≠ j → ℓ j ≠ 0 → (ℓ j).natAbs ≤ (ℓ i).natAbs →
        ∃ (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) (g : ℤ), g ≠ 0 ∧
          Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
            Pi.single (Fin.last n) g := by
      intro i j hij hj hle
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (ℓ i + t * ℓ j).natAbs < (ℓ i).natAbs := by
        rcases lt_or_gt_of_ne hj with h | h <;> rcases le_or_gt 0 (ℓ i) with h' | h'
        all_goals first
          | exact ⟨1, by omega⟩
          | exact ⟨-1, by omega⟩
      have hji : j ≠ i := fun h => hij h.symm
      obtain ⟨ℓ', hℓ'def⟩ : ∃ ℓ' : Fin (n + 1) → ℤ,
          ℓ' = Matrix.vecMul ℓ (Matrix.transvection j i t) := ⟨_, rfl⟩
      have hℓ' : ∀ b, ℓ' b = ℓ b + if b = i then t * ℓ j else 0 := by
        intro b
        rw [hℓ'def]
        exact vecMul_transvection ℓ j i t b
      have hlt : ∑ b, (ℓ' b).natAbs < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro b _
          rw [hℓ']
          by_cases hb : b = i
          · subst hb
            simpa using ht.le
          · simp [hb]
        · exact ⟨i, Finset.mem_univ _, by rw [hℓ']; simpa using ht⟩
      have hne : ℓ' ≠ 0 := by
        intro h0
        have h1 := congrFun h0 j
        rw [hℓ'] at h1
        simp [hji] at h1
        exact hj h1
      obtain ⟨V, g, hg, hV⟩ := ih _ hlt ℓ' rfl hne
      refine ⟨shearUnit j i hji t * V, g, hg, ?_⟩
      rw [Units.val_mul, ← Matrix.vecMul_vecMul, shearUnit_val, ← hℓ'def]
      exact hV
    obtain ⟨i, j, hij, hi, hj⟩ := hA
    rcases le_total (ℓ j).natAbs (ℓ i).natAbs with h | h
    · exact key i j hij hj h
    · exact key j i (fun h' => hij h'.symm) hi h
  · -- exactly one nonzero entry `k`: move it to the last place
    push Not at hA
    obtain ⟨k, hk⟩ : ∃ k, ℓ k ≠ 0 := by
      by_contra h
      push Not at h
      exact hℓ (funext h)
    have hz : ∀ b, b ≠ k → ℓ b = 0 := fun b hb => hA k b (fun h => hb h.symm) hk
    by_cases hkl : k = Fin.last n
    · subst hkl
      refine ⟨1, ℓ (Fin.last n), hk, ?_⟩
      rw [Units.val_one, Matrix.vecMul_one]
      funext b
      by_cases hb : b = Fin.last n
      · subst hb
        rw [Pi.single_eq_same]
      · rw [hz b hb, Pi.single_eq_of_ne hb]
    · have hlk : Fin.last n ≠ k := fun h => hkl h.symm
      refine ⟨shearUnit k (Fin.last n) hkl 1 * shearUnit (Fin.last n) k hlk (-1),
        ℓ k, hk, ?_⟩
      rw [Units.val_mul, ← Matrix.vecMul_vecMul, shearUnit_val, shearUnit_val]
      funext b
      have hlast : ℓ (Fin.last n) = 0 := hz _ hlk
      simp only [vecMul_transvection]
      by_cases hbk : b = k
      · subst hbk
        rw [Pi.single_eq_of_ne hkl]
        simp [hkl, hlast]
      · by_cases hbl : b = Fin.last n
        · subst hbl
          rw [Pi.single_eq_same]
          simp [hlast, hlk]
        · rw [Pi.single_eq_of_ne hbl]
          simp [hbk, hbl, hz b hbk]

/-- Unimodular completion: a nonzero `ℓ ∈ ℤ^(n+1)` is `g` times the last row of a unimodular
matrix `U`. -/
lemma exists_unimod_row (n : ℕ) (ℓ : Fin (n + 1) → ℤ) (hℓ : ℓ ≠ 0) :
    ∃ (U Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g : ℤ), g ≠ 0 ∧ U * Uinv = 1 ∧
      Uinv * U = 1 ∧ ∀ j, ℓ j = g * U (Fin.last n) j := by
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ ℓ rfl hℓ
  refine ⟨((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ), g, hg, Units.inv_mul V, Units.mul_inv V, ?_⟩
  have hback : Matrix.vecMul (Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ))
      ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = ℓ := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  rw [hV, Matrix.single_vecMul] at hback
  intro j
  rw [← hback]
  simp [Matrix.row_apply]

/-! ### 2. Composition, identity and block unimodular maps -/

namespace UnimodularAffine

/-- Composition `S ∘ T` of unimodular affine maps. -/
def compose {d : ℕ} (S T : UnimodularAffine d) : UnimodularAffine d where
  mat := S.mat * T.mat
  inv := T.inv * S.inv
  shift := S.applyI T.shift
  mul_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T.mat, T.mul_inv, Matrix.one_mul, S.mul_inv]
  inv_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.inv, S.inv_mul, Matrix.one_mul, T.inv_mul]

lemma applyI_compose {d : ℕ} (S T : UnimodularAffine d) (x : IntPt d) :
    (S.compose T).applyI x = S.applyI (T.applyI x) := by
  funext i
  simp only [applyI, compose, Matrix.mul_apply]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  ring

/-- The identity unimodular affine map. -/
def ident (d : ℕ) : UnimodularAffine d where
  mat := 1
  inv := 1
  shift := 0
  mul_inv := by simp
  inv_mul := by simp

lemma ident_applyI (d : ℕ) (x : IntPt d) : (ident d).applyI x = x := by
  funext i
  simp [applyI, ident, Matrix.one_apply]

/-- Block map on `ℤ^(r+m)`: `(x', x'') ↦ (U x' + s, x'')`. -/
def block {r m : ℕ} (U Uinv : Matrix (Fin r) (Fin r) ℤ) (h1 : U * Uinv = 1)
    (h2 : Uinv * U = 1) (s : IntPt r) : UnimodularAffine (r + m) where
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin m) (Fin m) ℤ))
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Uinv 0 0 (1 : Matrix (Fin m) (Fin m) ℤ))
  shift := joinI s 0
  mul_inv := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp [h1]
  inv_mul := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp [h2]

lemma block_applyI_joinI {r m : ℕ} (U Uinv : Matrix (Fin r) (Fin r) ℤ) (h1 : U * Uinv = 1)
    (h2 : Uinv * U = 1) (s : IntPt r) (yb : IntPt r) :
    (block (m := m) U Uinv h1 h2 s).applyI (joinI yb 0) =
      joinI (fun i => (∑ j, U i j * yb j) + s i) 0 := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [applyI, block, Fin.sum_univ_add, joinI, Matrix.reindex_apply]
  · simp [applyI, block, Fin.sum_univ_add, joinI, Matrix.reindex_apply]

end UnimodularAffine

/-! ### 3. The minimal coordinate subspace and the reduction to `core` -/

/-- Observers of `T X` whose coordinates with index `≥ r` all vanish. -/
def lowObs {d : ℕ} (X : Finset (IntPt d)) (T : UnimodularAffine d) (r : ℕ) : Set (IntPt d) :=
  { y | y ∈ ObsSet (X.image T.applyI) ∧ ∀ i : Fin d, r ≤ i.val → y i = 0 }

lemma mem_lowObs {d : ℕ} (X : Finset (IntPt d)) (T : UnimodularAffine d) (r : ℕ) (y : IntPt d) :
    y ∈ lowObs X T r ↔ IsObserver (X.image T.applyI) y ∧ ∀ i : Fin d, r ≤ i.val → y i = 0 :=
  Iff.rfl

theorem hasArithLine_of_core
    (core : ∀ (r m : ℕ) (Y : Finset (IntPt (r + m))), 0 < r →
      (Omega Y).Infinite → HMin Y → HasArithLine (ObsSet Y))
    {d : ℕ} (X : Finset (IntPt d)) (hinf : (ObsSet X).Infinite) :
    HasArithLine (ObsSet X) := by
  classical
  have hd : ∃ T : UnimodularAffine d, (lowObs X T d).Infinite := by
    refine ⟨UnimodularAffine.ident d, hinf.mono ?_⟩
    intro y hy
    rw [mem_lowObs]
    refine ⟨?_, fun i hi => absurd i.isLt (not_lt.mpr hi)⟩
    have hid : (UnimodularAffine.ident d).applyI = id :=
      funext (UnimodularAffine.ident_applyI d)
    rw [hid, Finset.image_id]
    exact hy
  have hex : ∃ r, ∃ T : UnimodularAffine d, (lowObs X T r).Infinite := ⟨d, hd⟩
  obtain ⟨r, ⟨T, hT⟩, hmin, hrd⟩ : ∃ r, (∃ T : UnimodularAffine d, (lowObs X T r).Infinite) ∧
      (∀ r' < r, ¬ ∃ T : UnimodularAffine d, (lowObs X T r').Infinite) ∧ r ≤ d :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r' h => Nat.find_min hex h, Nat.find_min' hex hd⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = r + m := ⟨d - r, by omega⟩
  have hr0 : r ≠ 0 := by
    intro h0
    apply hT
    apply (Set.finite_singleton (0 : IntPt (r + m))).subset
    intro y hy
    exact funext fun i => hy.2 i (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  -- the normal form
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (IntPt (n + 1 + m)), Y = X.image T.applyI := ⟨_, rfl⟩
  -- `Omega Y` is infinite
  have hOmega : (Omega Y).Infinite := by
    intro hfin
    apply hT
    apply (hfin.image (fun yb => joinI yb (0 : IntPt m))).subset
    intro y hy
    rw [mem_lowObs] at hy
    have hy0 : joinI (splitL y) (0 : IntPt m) = y := by
      conv_rhs => rw [← joinI_split y]
      congr 1
      funext j
      exact (hy.2 _ (by rw [Fin.val_natAdd]; omega)).symm
    refine ⟨splitL y, ?_, hy0⟩
    show IsObserver Y (joinI (splitL y) 0)
    rw [hy0, hY]
    exact hy.1
  -- minimality `HMin Y`
  have hH : HMin Y := by
    intro ℓ hℓ c
    by_contra hA
    have hA' : Set.Infinite { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } := hA
    obtain ⟨U, Uinv, g, hg, h1, h2, hℓU⟩ := exists_unimod_row n ℓ hℓ
    have hdot : ∀ yb : IntPt (n + 1), dotI ℓ yb = g * ∑ j, U (Fin.last n) j * yb j := by
      intro yb
      unfold dotI
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [hℓU j]; ring)
    obtain ⟨yb0, hyb0⟩ := hA'.nonempty
    obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = ∑ j, U (Fin.last n) j * yb0 j := ⟨_, rfl⟩
    have hc : c = g * c' := by rw [← hyb0.2, hdot, hc']
    have hrow : ∀ yb, yb ∈ { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } →
        ∑ j, U (Fin.last n) j * yb j = c' := by
      intro yb hyb
      apply mul_left_cancel₀ hg
      rw [← hdot, hyb.2, hc]
    obtain ⟨B, hB⟩ : ∃ B : UnimodularAffine (n + 1 + m),
        B = UnimodularAffine.block U Uinv h1 h2 (Pi.single (Fin.last n) (-c')) := ⟨_, rfl⟩
    have hinj : Set.InjOn (fun yb : IntPt (n + 1) => B.applyI (joinI yb 0))
        { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } := by
      intro a _ b _ hab
      have h3 := congrArg splitL (B.applyI_injective hab)
      simpa only [splitL_joinI] using h3
    apply hmin n (Nat.lt_succ_self n)
    refine ⟨B.compose T, (hA'.image hinj).mono ?_⟩
    rintro _ ⟨yb, hyb, rfl⟩
    rw [mem_lowObs]
    refine ⟨?_, ?_⟩
    · have hobs := (B.isObserver_iff_map Y (joinI yb 0)).mp hyb.1
      have himg : Y.image B.applyI = X.image (B.compose T).applyI := by
        rw [hY, Finset.image_image]
        congr 1
        funext x
        exact (UnimodularAffine.applyI_compose B T x).symm
      rw [← himg]
      exact hobs
    · intro i hi
      show B.applyI (joinI yb 0) i = 0
      rw [hB, UnimodularAffine.block_applyI_joinI]
      revert hi
      refine Fin.addCases (fun i hi => ?_) (fun j _ => ?_) i
      · have hlt := i.isLt
        rw [Fin.val_castAdd] at hi
        have hil : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hil
        simp only [joinI, Fin.addCases_left, Pi.single_eq_same]
        rw [hrow yb hyb]
        ring
      · simp [joinI]
  -- apply the core theorem and transport back
  have hline := core (n + 1) m Y (Nat.succ_pos n) hOmega hH
  rw [hY] at hline
  exact (UnimodularAffine.hasArithLine_iff_map T X).mpr hline

end AHSQ22
