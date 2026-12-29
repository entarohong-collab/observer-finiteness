module

public import Q22F_Basic
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

@[expose] public section


/-!
# Rational polytopes `{ω ≥ 0, A ω = b}` are convex hulls of finitely many rational points

This replaces the appeal to the Minkowski–Weyl theorem in Section 3 of the paper:
every extreme point of a bounded rational polyhedron in standard form is rational,
there are finitely many of them, and by the Krein–Milman theorem the polyhedron is
their convex hull.
-/

namespace AHSQ22

open scoped BigOperators

section RatKernel

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- A rational matrix with a nonzero real kernel vector has a nonzero rational kernel vector. -/
theorem exists_rat_ker_of_real_ker (N : κ → n → ℚ) (θ : n → ℝ) (hθ : θ ≠ 0)
    (h : ∀ k, ∑ j, (N k j : ℝ) * θ j = 0) :
    ∃ q : n → ℚ, q ≠ 0 ∧ ∀ k, ∑ j, N k j * q j = 0 := by
  classical
  by_contra hno
  push Not at hno
  let A_Q : Matrix κ n ℚ := fun k j => N k j
  have hinj : LinearMap.ker A_Q.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hxz
    obtain ⟨k, hk⟩ := hno x hxz
    apply hk
    have hk0 : (A_Q.mulVec x) k = 0 := congrFun (LinearMap.mem_ker.mp hx) k
    simpa [A_Q, Matrix.mulVec, dotProduct] using hk0
  obtain ⟨g, hg⟩ := A_Q.mulVecLin.exists_leftInverse_of_injective hinj
  let B_Q : Matrix n κ ℚ := LinearMap.toMatrix' g
  have hBA_Q : B_Q * A_Q = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
    have hAQ : LinearMap.toMatrix' A_Q.mulVecLin = A_Q := by
      ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hAQ] at h1
    exact h1
  let A_R : Matrix κ n ℝ := A_Q.map (algebraMap ℚ ℝ)
  let B_R : Matrix n κ ℝ := B_Q.map (algebraMap ℚ ℝ)
  have hBA_R : B_R * A_R = 1 := by
    rw [← Matrix.map_mul, hBA_Q, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)]
  have hARθ : A_R.mulVec θ = 0 := by
    funext k
    change ∑ j, (algebraMap ℚ ℝ) (N k j) * θ j = 0
    simpa using h k
  apply hθ
  calc θ = (1 : Matrix n n ℝ).mulVec θ := (Matrix.one_mulVec θ).symm
    _ = (B_R * A_R).mulVec θ := by rw [hBA_R]
    _ = B_R.mulVec (A_R.mulVec θ) := (Matrix.mulVec_mulVec θ B_R A_R).symm
    _ = 0 := by rw [hARθ, Matrix.mulVec_zero]

end RatKernel

section Poly

variable {ι κ : Type*} [Fintype ι]

/-- Real points of the rational polyhedron `{ω ≥ 0, A ω = b}`. -/
def polyR (A : κ → ι → ℚ) (b : κ → ℚ) : Set (ι → ℝ) :=
  { ω | (∀ i, 0 ≤ ω i) ∧ ∀ k, ∑ i, (A k i : ℝ) * ω i = b k }

/-- Coordinatewise cast `ℚ^ι → ℝ^ι`. -/
def castQ (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)

lemma polyR_convex (A : κ → ι → ℚ) (b : κ → ℚ) : Convex ℝ (polyR A b) := by
  intro x hx y hy a c ha hc hac
  refine ⟨fun i => ?_, fun k => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : ∑ i, (A k i : ℝ) * (a * x i + c * y i) =
        a * ∑ i, (A k i : ℝ) * x i + c * ∑ i, (A k i : ℝ) * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e, hx.2 k, hy.2 k]
    linear_combination (b k : ℝ) * hac

lemma polyR_isClosed (A : κ → ι → ℚ) (b : κ → ℚ) : IsClosed (polyR A b) := by
  have h1 : IsClosed {ω : ι → ℝ | ∀ i, 0 ≤ ω i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {ω : ι → ℝ | ∀ k, ∑ i, (A k i : ℝ) * ω i = b k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const
  exact h1.inter h2

lemma polyR_isCompact (A : κ → ι → ℚ) (b : κ → ℚ)
    (hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1) : IsCompact (polyR A b) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1))) (polyR_isClosed A b)
  intro ω hω
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  exact fun i => ⟨hω.1 i, hbdd ω hω i⟩

/-- At an extreme point, no nonzero kernel direction of `A` is supported on the support. -/
lemma extreme_indep (A : κ → ι → ℚ) (b : κ → ℚ) {ω : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ)
    (δ : ι → ℝ) (hδS : ∀ i, ω i = 0 → δ i = 0) (hδA : ∀ k, ∑ i, (A k i : ℝ) * δ i = 0) :
    δ = 0 := by
  classical
  rw [mem_extremePoints] at hω
  obtain ⟨hωP, hext⟩ := hω
  by_contra hδ
  obtain ⟨i0, hi0⟩ : ∃ i0, δ i0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hδ (funext hall)
  let f : ι → ℝ := fun i => if ω i = 0 then 1 else ω i / (|δ i| + 1)
  have hf_pos : ∀ i, 0 < f i := by
    intro i
    by_cases h0 : ω i = 0
    · simp [f, h0]
    · have hpos : 0 < ω i := lt_of_le_of_ne (hωP.1 i) (Ne.symm h0)
      simp only [f, h0, ite_false]
      positivity
  let ε : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ f
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr (fun i _ => hf_pos i)
  have hε_le : ∀ i, ε ≤ f i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hsmall : ∀ i, ε * |δ i| ≤ ω i := by
    intro i
    by_cases h0 : ω i = 0
    · simp [hδS i h0, h0]
    · have hpos : 0 < ω i := lt_of_le_of_ne (hωP.1 i) (Ne.symm h0)
      have hfi : f i = ω i / (|δ i| + 1) := by simp [f, h0]
      have h1 := hε_le i
      rw [hfi, le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg (δ i), hε_pos.le]
  have hmem : ∀ s : ℝ, |s| ≤ 1 → ω + (s * ε) • δ ∈ polyR A b := by
    intro s hs
    refine ⟨fun i => ?_, fun k => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |s * ε * δ i| ≤ ε * |δ i| := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos]
        have := mul_le_mul_of_nonneg_right hs (mul_nonneg hε_pos.le (abs_nonneg (δ i)))
        linarith [this]
      have h2 := neg_abs_le (s * ε * δ i)
      linarith [hsmall i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : ∑ i, (A k i : ℝ) * (ω i + s * ε * δ i) =
          ∑ i, (A k i : ℝ) * ω i + s * ε * ∑ i, (A k i : ℝ) * δ i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [e, hωP.2 k, hδA k, mul_zero, add_zero]
  have hx1 := hmem (-1) (by norm_num)
  have hx2 := hmem 1 (by norm_num)
  have hseg : ω ∈ openSegment ℝ (ω + ((-1) * ε) • δ) (ω + (1 * ε) • δ) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨h1, _⟩ := hext _ hx1 _ hx2 hseg
  have h3 : ((-1) * ε) • δ = 0 := by
    have := congrArg (fun v => v - ω) h1
    simpa using this
  have h4 : ((-1) * ε) * δ i0 = 0 := by
    have := congrFun h3 i0
    simpa [smul_eq_mul] using this
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact hi0 h5

/-- Every extreme point of `{ω ≥ 0, A ω = b}` is rational. -/
lemma extreme_rational [DecidableEq ι] [Fintype κ] (A : κ → ι → ℚ) (b : κ → ℚ) {ω : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ) : ∃ q : ι → ℚ, castQ q = ω := by
  classical
  have hωP : ω ∈ polyR A b := (mem_extremePoints.mp hω).1
  let N : κ ⊕ ι → Option ι → ℚ := fun r j =>
    match r, j with
    | Sum.inl k, some i => A k i
    | Sum.inl k, none => - b k
    | Sum.inr i, some i' => if i' = i ∧ ω i = 0 then 1 else 0
    | Sum.inr _, none => 0
  let θ : Option ι → ℝ := fun j =>
    match j with
    | some i => ω i
    | none => 1
  have hθ : θ ≠ 0 := by
    intro h
    have := congrFun h none
    simp [θ] at this
  have hker : ∀ r, ∑ j, (N r j : ℝ) * θ j = 0 := by
    intro r
    rcases r with k | i
    · rw [Fintype.sum_option]
      simp only [N, θ, Rat.cast_neg, mul_one]
      rw [hωP.2 k]; ring
    · rw [Fintype.sum_option]
      simp only [N, θ, Rat.cast_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_single i]
      · by_cases h0 : ω i = 0
        · simp [h0]
        · simp [h0]
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨q, hq_ne, hq_ker⟩ := exists_rat_ker_of_real_ker N θ hθ hker
  let τ : ℚ := q none
  let q' : ι → ℚ := fun i => q (some i)
  have hrowA : ∀ k, ∑ i, A k i * q' i = b k * τ := by
    intro k
    have h := hq_ker (Sum.inl k)
    rw [Fintype.sum_option] at h
    simp only [N] at h
    simp only [q', τ]
    linarith
  have hrowS : ∀ i, ω i = 0 → q' i = 0 := by
    intro i h0
    have h := hq_ker (Sum.inr i)
    rw [Fintype.sum_option] at h
    simp only [N, zero_mul, zero_add] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [h0, q'] using h
    · intro i' _ hi'; simp [hi']
    · intro h'; exact absurd (Finset.mem_univ i) h'
  by_cases hτ : τ = 0
  · exfalso
    have hδ := extreme_indep A b hω (castQ q')
      (fun i h0 => by simp [castQ, hrowS i h0])
      (fun k => by
        have h := hrowA k
        rw [hτ, mul_zero] at h
        have h' : ((∑ i, A k i * q' i : ℚ) : ℝ) = 0 := by rw [h]; simp
        push_cast at h'
        simpa [castQ] using h')
    apply hq_ne
    funext j
    rcases j with _ | i
    · exact hτ
    · have := congrFun hδ i
      simpa [castQ, q'] using this
  · refine ⟨fun i => q' i / τ, ?_⟩
    have hδ := extreme_indep A b hω (ω - castQ (fun i => q' i / τ))
      (fun i h0 => by simp [castQ, hrowS i h0, h0])
      (fun k => by
        have h := hrowA k
        have h' : ∑ i, A k i * (q' i / τ) = b k := by
          have e : ∑ i, A k i * (q' i / τ) = (∑ i, A k i * q' i) / τ := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
          rw [e, h]; field_simp
        have h'' : ((∑ i, A k i * (q' i / τ) : ℚ) : ℝ) = (b k : ℝ) := by rw [h']
        push_cast at h''
        simp only [Pi.sub_apply, castQ, mul_sub, Finset.sum_sub_distrib]
        push_cast
        rw [hωP.2 k, h'', sub_self])
    funext i
    have := congrFun hδ i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm

lemma extreme_eq_of_support (A : κ → ι → ℚ) (b : κ → ℚ) {ω ω' : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ) (hω' : ω' ∈ (polyR A b).extremePoints ℝ)
    (hsupp : ∀ i, ω i = 0 ↔ ω' i = 0) : ω = ω' := by
  have hP := (mem_extremePoints.mp hω).1
  have hP' := (mem_extremePoints.mp hω').1
  have h := extreme_indep A b hω (ω - ω')
    (fun i hi => by simp [hi, (hsupp i).1 hi])
    (fun k => by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hP.2 k, hP'.2 k, sub_self])
  exact sub_eq_zero.mp h

lemma extremePoints_finite (A : κ → ι → ℚ) (b : κ → ℚ) :
    ((polyR A b).extremePoints ℝ).Finite := by
  classical
  apply Set.Finite.of_finite_image (f := fun ω : ι → ℝ => Finset.univ.filter (fun i => ω i = 0))
  · exact Set.toFinite _
  · intro ω hω ω' hω' heq
    apply extreme_eq_of_support A b hω hω'
    intro i
    have := congrArg (fun s : Finset ι => i ∈ s) heq
    simpa using this

/-- **Rational vertices.** A bounded rational polyhedron in standard form is the convex hull
of finitely many of its rational points. -/
theorem polyR_subset_convexHull_rat [DecidableEq ι] [Fintype κ] (A : κ → ι → ℚ) (b : κ → ℚ)
    (hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1) :
    ∃ E : Finset (ι → ℚ), (∀ e ∈ E, castQ e ∈ polyR A b) ∧
      polyR A b ⊆ convexHull ℝ (castQ '' (E : Set (ι → ℚ))) := by
  classical
  have hfin := extremePoints_finite A b
  have hrat : ∀ ω ∈ (polyR A b).extremePoints ℝ, ∃ q, castQ q = ω :=
    fun ω h => extreme_rational A b h
  let g : (ι → ℝ) → (ι → ℚ) := fun ω =>
    if h : ω ∈ (polyR A b).extremePoints ℝ then Classical.choose (hrat ω h) else 0
  have hg : ∀ ω ∈ (polyR A b).extremePoints ℝ, castQ (g ω) = ω := by
    intro ω h
    have hg' : g ω = Classical.choose (hrat ω h) := by simp [g, h]
    rw [hg']
    exact Classical.choose_spec (hrat ω h)
  have himg : castQ '' ((hfin.toFinset.image g : Finset (ι → ℚ)) : Set (ι → ℚ)) =
      (polyR A b).extremePoints ℝ := by
    ext ω
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [Finset.coe_image] at he
      obtain ⟨ω', hω', rfl⟩ := he
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hω'
      rw [hg ω' hω']
      exact hω'
    · intro hω
      refine ⟨g ω, ?_, hg ω hω⟩
      rw [Finset.coe_image]
      exact ⟨ω, by rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hω, rfl⟩
  refine ⟨hfin.toFinset.image g, ?_, ?_⟩
  · intro e he
    have he' : castQ e ∈ castQ '' ((hfin.toFinset.image g : Finset (ι → ℚ)) : Set (ι → ℚ)) :=
      ⟨e, he, rfl⟩
    rw [himg] at he'
    exact (mem_extremePoints.mp he').1
  · have hKM := closure_convexHull_extremePoints (polyR_isCompact A b hbdd) (polyR_convex A b)
    rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
    rw [himg, hKM]

end Poly

end AHSQ22
