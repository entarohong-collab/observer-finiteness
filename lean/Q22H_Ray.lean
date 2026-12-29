module

public import Q22H_Cert

@[expose] public section


/-!
# The ray test without hypotheses (Theorem 1.2, normalized ray `p₀ + k M e₁`)

The original module `AHS_Q22_RayDecide` proves the correctness of Algorithm 4.1 given the
outputs of its linear programs (`ConstantFiberSpec`) and a finite set `Z` covering the
feasible projections.  Here these outputs are shown to exist: the weight polytopes `Λ(z'')`
are convex hulls of finitely many rational points (module `Q22F_Poly`), so in the
constant-slope case `λ₀`, `L`, `U` are rational and attained, and `Z` can be taken inside a box.
The result is an unconditional equivalence between `p₀ + ℤ_{≥0} M e₁ ⊆ Obs(X)` and the checks
of Algorithm 4.1.
-/

namespace AHSQ22

open scoped BigOperators

variable {m : ℕ} (X : Finset (IntPt (1 + m))) (c : IntPt m)

/-- Finitely many rational weight vectors whose convex hull is `Λ(z'')`. -/
structure RayVerts (z'' : IntPt m) where
  s : ℕ
  hs : 0 < s
  lam : Fin s → ℚ
  cw : Fin s → IntPt (1 + m) → ℚ
  feas : ∀ i, InWeightPoly X c z'' (lam i : ℝ) (fun x => (cw i x : ℝ))
  decomp : ∀ w0 wt, InWeightPoly X c z'' w0 wt → ∃ μ : Fin s → ℝ, (∀ i, 0 ≤ μ i) ∧
    ∑ i, μ i = 1 ∧ w0 = ∑ i, μ i * (lam i : ℝ) ∧ ∀ x ∈ X, wt x = ∑ i, μ i * (cw i x : ℝ)

theorem exists_rayVerts (z'' : IntPt m) (hfe : ∃ w0 wt, InWeightPoly X c z'' w0 wt) :
    Nonempty (RayVerts X c z'') := by
  classical
  let A : Option (Fin m) → Option {x // x ∈ X} → ℚ := fun k i =>
    Option.elim k 1 (fun j => Option.elim i (c j : ℚ) (fun x => (tailI x.1 j : ℚ)))
  let b : Option (Fin m) → ℚ := fun k => Option.elim k 1 (fun j => (z'' j : ℚ))
  let toω : ℝ → (IntPt (1 + m) → ℝ) → Option {x // x ∈ X} → ℝ := fun w0 wt i =>
    Option.elim i w0 (fun x => wt x.1)
  have hto : ∀ w0 wt, InWeightPoly X c z'' w0 wt → toω w0 wt ∈ polyR A b := by
    intro w0 wt hf
    refine ⟨fun i => ?_, fun k => ?_⟩
    · rcases i with _ | x
      · exact hf.1
      · exact hf.2.1 x.1 x.2
    · rcases k with _ | j
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_one, one_mul]
        rw [Finset.sum_coe_sort X (fun x => wt x)]
        exact hf.2.2.1
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_intCast]
        rw [Finset.sum_coe_sort X (fun x => (tailI x j : ℝ) * wt x)]
        rw [← hf.2.2.2 j]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro x _
          ring
  have hof : ∀ ω ∈ polyR A b,
      InWeightPoly X c z'' (ω none) (fun x => if h : x ∈ X then ω (some ⟨x, h⟩) else 0) := by
    intro ω hω
    have hrow : ∀ k, ∑ i, (A k i : ℝ) * ω i = b k := hω.2
    have hsumX : ∀ g : IntPt (1 + m) → ℝ,
        ∑ x ∈ X, (if h : x ∈ X then ω (some ⟨x, h⟩) else 0) * g x =
          ∑ x : {x // x ∈ X}, ω (some x) * g x.1 := by
      intro g
      rw [← Finset.sum_coe_sort X]
      apply Finset.sum_congr rfl
      intro x _
      simp [x.2]
    refine ⟨hω.1 none, fun x hx => ?_, ?_, fun j => ?_⟩
    · simp only [hx, dite_true]
      exact hω.1 _
    · have h0 := hrow none
      rw [Fintype.sum_option] at h0
      simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
      have e := hsumX (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      exact h0
    · have hj := hrow (some j)
      rw [Fintype.sum_option] at hj
      simp only [A, b, Option.elim, Rat.cast_intCast] at hj
      rw [hsumX (fun x => (tailI x j : ℝ)), ← hj]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro x _
        ring
  have hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1 := by
    intro ω hω i
    have h0 := hω.2 none
    simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
    have h1 : ω i ≤ ∑ j, ω j := Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)
    linarith
  obtain ⟨E, hE, hsub⟩ := polyR_subset_convexHull_rat A b hbdd
  obtain ⟨w00, wt0, hf0⟩ := hfe
  have hEne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with h | h
    · exfalso
      have := hsub (hto w00 wt0 hf0)
      rw [h, Finset.coe_empty, Set.image_empty, convexHull_empty] at this
      exact this
    · exact h
  let s := E.card
  have hs : 0 < s := Finset.card_pos.mpr hEne
  let ev : Fin s → Option {x // x ∈ X} → ℚ := fun i => (E.equivFin.symm i).1
  have hev : ∀ i, ev i ∈ E := fun i => (E.equivFin.symm i).2
  let lam : Fin s → ℚ := fun i => ev i none
  let cw : Fin s → IntPt (1 + m) → ℚ := fun i x => if h : x ∈ X then ev i (some ⟨x, h⟩) else 0
  have hcw : ∀ i, (fun x => (cw i x : ℝ)) =
      (fun x => if h : x ∈ X then castQ (ev i) (some ⟨x, h⟩) else 0) := by
    intro i
    funext x
    by_cases h : x ∈ X <;> simp [cw, h, castQ]
  have hsumE : ∀ g : (Option {x // x ∈ X} → ℝ) → ℝ,
      ∑ y ∈ E.image castQ, g y = ∑ i : Fin s, g (castQ (ev i)) := by
    intro g
    rw [Finset.sum_image (fun a _ b _ h => castQ_injective h)]
    rw [← Finset.sum_coe_sort E]
    exact (Equiv.sum_comp E.equivFin.symm (fun e => g (castQ e.1))).symm
  refine ⟨⟨s, hs, lam, cw, fun i => ?_, fun w0 wt hf => ?_⟩⟩
  · rw [hcw i]
    exact hof _ (hE _ (hev i))
  · have hmem := hsub (hto w0 wt hf)
    rw [← Finset.coe_image, Finset.mem_convexHull] at hmem
    obtain ⟨ν, hν0, hν1, hνc⟩ := hmem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hν1] at hνc
    have hcoord : ∀ k, toω w0 wt k = ∑ i : Fin s, ν (castQ (ev i)) * castQ (ev i) k := by
      intro k
      rw [← hνc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id]
      exact hsumE (fun y => ν y * y k)
    refine ⟨fun i => ν (castQ (ev i)), fun i => hν0 _ (Finset.mem_image_of_mem _ (hev i)),
      ?_, ?_, fun x hx => ?_⟩
    · rw [← hν1]
      exact (hsumE ν).symm
    · have := hcoord none
      simpa [toω, castQ, lam] using this
    · have := hcoord (some ⟨x, hx⟩)
      simpa [toω, castQ, cw, hx] using this

/-- In the constant-slope case the linear programs of Algorithm 4.1 have rational optimal
values, attained at feasible points. -/
theorem exists_constantFiberSpec (z'' : IntPt m) (hfe : ∃ w0 wt, InWeightPoly X c z'' w0 wt)
    (hconst : ∀ w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 →
      w1 = w2) :
    Nonempty (ConstantFiberSpec X c z'') := by
  classical
  obtain ⟨V⟩ := exists_rayVerts X c z'' hfe
  have hne : (Finset.univ : Finset (Fin V.s)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, V.hs⟩⟩
  let f : Fin V.s → ℚ := fun i => ∑ x ∈ X, V.cw i x * (headI x : ℚ)
  have hf : ∀ i, ((f i : ℚ) : ℝ) = ∑ x ∈ X, (V.cw i x : ℝ) * (headI x : ℝ) := by
    intro i
    simp [f]
  let i0 : Fin V.s := ⟨0, V.hs⟩
  obtain ⟨iL, -, hiL⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨iU, -, hiU⟩ := Finset.exists_max_image Finset.univ f hne
  have hlamc : ∀ i, (V.lam i : ℝ) = V.lam i0 := fun i => hconst _ _ _ _ (V.feas i) (V.feas i0)
  have hval : ∀ w0 wt, InWeightPoly X c z'' w0 wt →
      ∃ μ : Fin V.s → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
        ∑ x ∈ X, wt x * (headI x : ℝ) = ∑ i, μ i * (f i : ℝ) := by
    intro w0 wt hw
    obtain ⟨μ, hμ0, hμ1, -, hwt⟩ := V.decomp w0 wt hw
    refine ⟨μ, hμ0, hμ1, ?_⟩
    calc ∑ x ∈ X, wt x * (headI x : ℝ)
        = ∑ x ∈ X, (∑ i, μ i * (V.cw i x : ℝ)) * (headI x : ℝ) :=
          Finset.sum_congr rfl fun x hx => by rw [hwt x hx]
      _ = ∑ i, μ i * (f i : ℝ) := by
          simp only [hf, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  refine ⟨⟨V.lam i0, f iL, f iU, fun w0 wt hw => ?_, fun w0 wt hw => ?_, ?_, ?_⟩⟩
  · exact hconst _ _ _ _ hw (V.feas i0)
  · obtain ⟨μ, hμ0, hμ1, he⟩ := hval w0 wt hw
    rw [he]
    constructor
    · calc ((f iL : ℚ) : ℝ) = ∑ i, μ i * (f iL : ℝ) := by rw [← Finset.sum_mul, hμ1, one_mul]
        _ ≤ ∑ i, μ i * (f i : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hiL i (Finset.mem_univ i)) (hμ0 i)
    · calc ∑ i, μ i * (f i : ℝ) ≤ ∑ i, μ i * (f iU : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hiU i (Finset.mem_univ i)) (hμ0 i)
        _ = ((f iU : ℚ) : ℝ) := by rw [← Finset.sum_mul, hμ1, one_mul]
  · refine ⟨fun x => (V.cw iL x : ℝ), ?_, (hf iL).symm⟩
    have := V.feas iL
    rwa [hlamc iL] at this
  · refine ⟨fun x => (V.cw iU x : ℝ), ?_, (hf iU).symm⟩
    have := V.feas iU
    rwa [hlamc iU] at this

/-- Over `c` itself the only weight is the apex, so `λ₀(c) = 1` forces `L = U = 0`. -/
lemma constantFiberSpec_c_clean (sp : ConstantFiberSpec X c c) (h1 : sp.lam0 = 1) :
    sp.L = 0 ∧ sp.U = 0 := by
  have key : ∀ wt : IntPt (1 + m) → ℝ, InWeightPoly X c c (sp.lam0 : ℝ) wt →
      ∑ x ∈ X, wt x * (headI x : ℝ) = 0 := by
    intro wt hw
    obtain ⟨-, hw0, hw1, -⟩ := hw
    rw [h1, Rat.cast_one] at hw1
    have hs : ∑ x ∈ X, wt x = 0 := by linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hw0).1 hs
    exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
  obtain ⟨wL, hwL, hL⟩ := sp.hL_attained
  obtain ⟨wU, hwU, hU⟩ := sp.hU_attained
  constructor
  · have := (key wL hwL).symm.trans hL
    exact_mod_cast this.symm
  · have := (key wU hwU).symm.trans hU
    exact_mod_cast this.symm

/-- The feasible projections lie in a box. -/
lemma inWeightPoly_bound {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (1 + m) → ℝ}
    (hw : InWeightPoly X c z'' w0 wt) (j : Fin m) :
    |(z'' j : ℝ)| ≤ |(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)| := by
  obtain ⟨hw0, hwx, hw1, hwz⟩ := hw
  rw [← hwz j]
  have hw0le : w0 ≤ 1 := by linarith [Finset.sum_nonneg hwx]
  calc |w0 * (c j : ℝ) + ∑ x ∈ X, wt x * (tailI x j : ℝ)|
      ≤ |w0 * (c j : ℝ)| + |∑ x ∈ X, wt x * (tailI x j : ℝ)| := abs_add_le _ _
    _ ≤ |(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)| := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg hw0]
          nlinarith [abs_nonneg (c j : ℝ)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          rw [abs_mul, abs_of_nonneg (hwx x hx)]
          have hle : wt x ≤ 1 := by
            have := Finset.single_le_sum hwx hx
            linarith
          nlinarith [abs_nonneg (tailI x j : ℝ)]

/-- **Theorem 1.2 (normalized ray), unconditional.**  For a ray `p₀ + k M e₁` (`M > 0`) that
avoids `X`, the ray lies in `Obs(X)` iff `w₀` is constant on every weight polytope `Λ(z'')`
and, for the resulting rational data `λ₀(z'')`, `L(z'')`, `U(z'')` on a finite set `Z` of
feasible projections, the finite checks of Algorithm 4.1 succeed. -/
theorem ray_test_iff (a0 : ℤ) (M : ℕ) (hM : 0 < M)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
      (∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 →
        w1 = w2) ∧
      ∃ (Z : Finset (IntPt m)) (_ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
        (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
        ∀ z'' (hz : z'' ∈ Z),
          if (specs z'' hz).lam0 = 0 then
            FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
          else if z'' = c then
            (specs z'' hz).lam0 = 1
          else
            MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U := by
  classical
  constructor
  · intro hall
    have hconst : ∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 →
        InWeightPoly X c z'' w2 wt2 → w1 = w2 := by
      intro z'' w1 w2 wt1 wt2 h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact growing_fiber_breaks_ray X a0 M hM c z'' w1 w2 wt1 wt2 h1 h2 hlt hall
      · exact growing_fiber_breaks_ray X a0 M hM c z'' w2 w1 wt2 wt1 h2 h1 hlt hall
    refine ⟨hconst, ?_⟩
    let B : Fin m → ℤ := fun j => ⌈|(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)|⌉
    let Z : Finset (IntPt m) := (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).filter
      fun z'' => ∃ w0 wt, InWeightPoly X c z'' w0 wt
    have hZ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z := by
      intro z'' w0 wt hw
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, w0, wt, hw⟩
      have := int_bound_of_abs_le (z'' j) _ (inWeightPoly_bound X c hw j)
      exact Finset.mem_Icc.2 this
    have hfeas : ∀ z'' ∈ Z, ∃ w0 wt, InWeightPoly X c z'' w0 wt :=
      fun z'' hz => (Finset.mem_filter.1 hz).2
    let specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z'' := fun z'' hz =>
      Classical.choice (exists_constantFiberSpec X c z'' (hfeas z'' hz) (hconst z''))
    refine ⟨Z, hZ, specs, ?_⟩
    exact (constant_slope_ray_iff X a0 M c hray_not_X Z hZ specs
      (fun hc h1 => constantFiberSpec_c_clean X c _ h1)).1 hall
  · rintro ⟨-, Z, hZ, specs, hcond⟩
    exact (constant_slope_ray_iff X a0 M c hray_not_X Z hZ specs
      (fun hc h1 => constantFiberSpec_c_clean X c _ h1)).2 hcond

end AHSQ22
