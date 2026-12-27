module

public import Q22F_Slice
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section


/-!
# Maximal-determinant simplices of a finite point set

For `f : Fin (d+1) → ℝ^d`, `simpM f` is the matrix whose `j`-th column is `f (j+1) - f 0`.
Among the finitely many simplices with vertices in a finite set `S` we take one with the
largest `|det|`.  By Cramer's rule every point of `S` then has barycentric coordinates of
absolute value at most `1` with respect to it.  If all these determinants vanish, `S` lies
in an affine hyperplane.
-/

namespace AHSQ22

open scoped BigOperators

/-- The edge matrix of the simplex `f 0, …, f d`: column `j` is `f (j+1) - f 0`. -/
def simpM {d : ℕ} (f : Fin (d + 1) → RealPt d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => f j.succ i - f 0 i

lemma simpM_update {d : ℕ} (f : Fin (d + 1) → RealPt d) (j : Fin d) (x : RealPt d) :
    simpM (Function.update f j.succ x) = (simpM f).updateCol j (fun i => x i - f 0 i) := by
  ext i k
  by_cases hk : k = j
  · subst hk
    simp [simpM, Function.update_apply, (Fin.succ_ne_zero k).symm]
  · simp [simpM, Function.update_apply, hk, (Fin.succ_ne_zero j).symm]

/-- A simplex of maximal `|det|` with vertices in `S`. -/
theorem exists_max_simplex {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) :
    ∃ f : Fin (d + 1) → RealPt d, (∀ i, f i ∈ S) ∧
      ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → |(simpM g).det| ≤ |(simpM f).det| := by
  classical
  have hne : (Fintype.piFinset fun _ : Fin (d + 1) => S).Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨fun _ => x, Fintype.mem_piFinset.2 fun _ => hx⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image _ (fun g => |(simpM g).det|) hne
  exact ⟨f, Fintype.mem_piFinset.1 hf, fun g hg => hmax g (Fintype.mem_piFinset.2 hg)⟩

/-- Cramer's rule: barycentric coordinates with respect to a maximal simplex are at most `1`
in absolute value. -/
theorem bary_bound {d : ℕ} {S : Finset (RealPt d)} {f : Fin (d + 1) → RealPt d}
    (hf : ∀ i, f i ∈ S)
    (hmax : ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → |(simpM g).det| ≤ |(simpM f).det|)
    (hdet : (simpM f).det ≠ 0) {x : RealPt d} (hx : x ∈ S) :
    ∃ lam : Fin d → ℝ, (∀ j, |lam j| ≤ 1) ∧
      ∀ i, x i - f 0 i = (simpM f).mulVec lam i := by
  classical
  let b : Fin d → ℝ := fun i => x i - f 0 i
  refine ⟨((simpM f).det)⁻¹ • (simpM f).cramer b, ?_, ?_⟩
  · intro j
    have hg : ∀ i, Function.update f j.succ x i ∈ S := by
      intro i
      by_cases hi : i = j.succ
      · subst hi; simpa using hx
      · simpa [Function.update_apply, hi] using hf i
    have h1 := hmax _ hg
    rw [simpM_update] at h1
    have hpos : 0 < |(simpM f).det| := abs_pos.2 hdet
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, Matrix.cramer_apply]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h1
  · intro i
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- A point with nonnegative barycentric coordinates lies in the convex hull. -/
lemma mem_convexHull_of_bary {d : ℕ} (S : Finset (RealPt d)) (f : Fin (d + 1) → RealPt d)
    (hf : ∀ i, f i ∈ S) (lam : Fin d → ℝ) (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j ≤ 1) :
    (fun i => f 0 i + (simpM f).mulVec lam i) ∈ convexHull ℝ (S : Set (RealPt d)) := by
  classical
  let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ j, lam j) lam
  have key : (fun i => f 0 i + (simpM f).mulVec lam i) = ∑ k, w k • f k := by
    ext i
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, simpM, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [show ∑ j, (f j.succ i - f 0 i) * lam j = ∑ j, lam j * f j.succ i - (∑ j, lam j) * f 0 i by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_ (fun k _ => subset_convexHull ℝ _ (hf k))
  · refine Fin.cases ?_ (fun j => ?_) k
    · simp only [w, Fin.cons_zero]; linarith
    · simp only [w, Fin.cons_succ]; exact h0 j
  · rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    ring

/-- If every simplex with vertices in `S` is degenerate, `S` lies in an affine hyperplane
through any of its points. -/
theorem exists_normal_of_det_zero {d : ℕ} (S : Finset (RealPt d)) {x0 : RealPt d}
    (hx0 : x0 ∈ S)
    (h : ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → (simpM g).det = 0) :
    ∃ a : RealPt d, a ≠ 0 ∧ ∀ x ∈ S, ∑ i, a i * (x i - x0 i) = 0 := by
  classical
  let T : Set (RealPt d) := (fun x => x - x0) '' (S : Set (RealPt d))
  by_cases hW : Submodule.span ℝ T = ⊤
  · exfalso
    obtain ⟨B, hBT, hspan, hli⟩ := exists_linearIndependent ℝ T
    have hBfin : B.Finite := (S.finite_toSet.image _).subset hBT
    let _ : Fintype B := hBfin.fintype
    have hspanB : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : B → RealPt d)) := by
      rw [Subtype.range_coe, hspan, hW]
    let bas := Module.Basis.mk hli hspanB
    have hcard : Fintype.card B = d := by
      have := Module.finrank_eq_card_basis bas
      rw [Module.finrank_fin_fun] at this
      exact this.symm
    let e : Fin d ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    have hcol : ∀ j, ∃ x ∈ S, x - x0 = (e j : RealPt d) := fun j => by
      obtain ⟨x, hx, hxe⟩ := hBT (e j).2
      exact ⟨x, hx, hxe⟩
    choose xs hxs hxe using hcol
    let g : Fin (d + 1) → RealPt d := Fin.cons x0 xs
    have hg : ∀ i, g i ∈ S := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using hx0
      · simpa [g] using hxs j
    have hcolg : (simpM g).col = fun j => (e j : RealPt d) := by
      funext j i
      have := congrFun (hxe j) i
      simp only [Pi.sub_apply] at this
      simp [Matrix.col, simpM, g, this]
    have hli' : LinearIndependent ℝ (simpM g).col := by
      rw [hcolg]
      exact hli.comp e e.injective
    have hunit := Matrix.linearIndependent_col_iff_isUnit.1 hli'
    have hdet : (simpM g).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
    exact hdet (h g hg)
  · obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hW)
    refine ⟨fun i => φ (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro ha
      apply hφ0
      apply LinearMap.ext
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp only [LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun ha i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · intro x hx
      have hxT : x - x0 ∈ Submodule.span ℝ T := Submodule.subset_span ⟨x, hx, rfl⟩
      have h0 := hφ hxT
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ φ] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, smul_eq_mul]
      ring

end AHSQ22
