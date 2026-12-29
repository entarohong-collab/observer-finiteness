module

public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-!
# Minkowski's linear forms theorem

For an invertible real `d × d` matrix `A` and positive bounds `c` with `|det A| < ∏ cᵢ`,
some nonzero integer vector `u` satisfies `|(A u)ᵢ| ≤ cᵢ` for every `i`.
This is Minkowski's convex body theorem (Mathlib) applied to the preimage of a box.
-/

namespace AHSQ22

open MeasureTheory

theorem minkowski_linear_forms {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) (h : |A.det| < ∏ i, c i) :
    ∃ u : Fin d → ℤ, u ≠ 0 ∧ ∀ i, |(A.mulVec (fun j => (u j : ℝ))) i| ≤ c i := by
  classical
  let b := Pi.basisFun ℝ (Fin d)
  have fund := ZSpan.isAddFundamentalDomain b (volume : Measure (Fin d → ℝ))
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' A
  let s : Set (Fin d → ℝ) := f ⁻¹' Set.Icc (-c) c
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Set.mem_preimage, Set.mem_Icc, map_neg] at hx ⊢
    exact ⟨neg_le_neg hx.2, neg_le.2 hx.1⟩
  have hconv : Convex ℝ s := (convex_Icc (-c) c).linear_preimage f
  have hb1 : Matrix.of ⇑b = 1 := by
    ext i j
    simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hvolF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain, hb1]
    simp
  have hdet : LinearMap.det f ≠ 0 := by
    simp only [f, LinearMap.det_toLin']
    exact hA
  have hpos : 0 < |A.det| := abs_pos.2 hA
  have hprod : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => (hc i).le
  have hvol : volume s = ENNReal.ofReal (|A.det|⁻¹ * (2 ^ d * ∏ i, c i)) := by
    simp only [s]
    rw [Measure.addHaar_preimage_linearMap volume hdet, Real.volume_Icc_pi]
    simp only [f, LinearMap.det_toLin', Pi.neg_apply, sub_neg_eq_add]
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))]
    congr 1
    · rw [abs_inv]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hc i])]
    congr 1
    rw [show (fun i => c i + c i) = fun i => 2 * c i from funext fun i => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) <
      volume s := by
    rw [hvolF, one_mul, Module.finrank_fin_fun, hvol,
      show (2 : ENNReal) ^ d = ENNReal.ofReal (2 ^ d) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp]
    have hprodpos : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
    rw [ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (inv_pos.2 hpos) (mul_pos (by positivity) hprodpos))]
    rw [show |A.det|⁻¹ * (2 ^ d * ∏ i, c i) = 2 ^ d * ((∏ i, c i) / |A.det|) by
      field_simp]
    have : 1 < (∏ i, c i) / |A.det| := (one_lt_div hpos).2 h
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  have : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    let g : (Fin d → ℤ) → ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup := fun u =>
      ⟨∑ i, u i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    refine Function.Surjective.countable (f := g) ?_
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨u, hu⟩ := hx'
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup) fund hsymm hconv hlt
  have hmem : (x : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hxu : (x : Fin d → ℝ) = fun j => (u j : ℝ) := by
    rw [← hu]
    ext j
    simp [b, Finset.sum_apply, Pi.single_apply]
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    apply hx0
    apply Subtype.ext
    rw [hxu]
    ext j
    simp
  · intro i
    have hx := hxs
    simp only [s, Set.mem_preimage, Set.mem_Icc, f, Matrix.toLin'_apply, hxu] at hx
    exact abs_le.2 ⟨by simpa using hx.1 i, hx.2 i⟩

end AHSQ22
