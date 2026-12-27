module

public import AHS_Q22_Defs
public import AHS_Q22_Core
public import AHS_Q22_RayDecide

@[expose] public section


namespace AHSQ22

/-! ### Main Entry-Point Theorems for AHS (2023) Question 22 (All Dimensions d >= 1) -/

/-- Structural slice decomposition of an observer set after unimodular alignment
    of a minimal-dimension rational affine subspace A = R^r x {0}^m (d = r + m). -/
structure MinimalSubspaceSliceDecomp {r m : ℕ} (X : Finset (IntPt (r + m))) where
  p0 : IntPt r
  w : IntPt r
  hw_ne : w ≠ 0
  hp0_obs : IsObserver X (joinI p0 0)
  Z : Finset (IntPt m)
  hZ_cover : ∀ (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    z'' ∈ Z
  certs : ∀ z'' ∈ Z, SliceLineCert X p0 w z''

/-- Theorem A (Arithmetic-Line & Arithmetic-Ray Characterization of Infinite Obs(X), All d = r + m):
    Given a unimodularly aligned minimal-dimension slice decomposition whenever Obs(X) is infinite,
    Obs(X) is infinite IF AND ONLY IF Obs(X) contains a bi-infinite arithmetic line,
    IF AND ONLY IF Obs(X) contains an arithmetic ray. -/
theorem ahs_q22_theorem_A {r m : ℕ} (X : Finset (IntPt (r + m)))
    (hDecomp : (ObsSet X).Infinite →
      ∃ T : UnimodularAffine (r + m), Nonempty (MinimalSubspaceSliceDecomp (X.image T.applyI))) :
    ((ObsSet X).Infinite ↔ HasArithLine (ObsSet X)) ∧
    ((ObsSet X).Infinite ↔ HasArithRay (ObsSet X)) := by
  have h1 : (ObsSet X).Infinite ↔ HasArithLine (ObsSet X) := by
    constructor
    · intro hinf
      rcases hDecomp hinf with ⟨T, ⟨D⟩⟩
      have hlineT : HasArithLine (ObsSet (X.image T.applyI)) :=
        step7_arithmetic_line_closure (X.image T.applyI) D.p0 D.w D.hw_ne D.hp0_obs D.Z D.hZ_cover D.certs
      exact (T.hasArithLine_iff_map X).mpr hlineT
    · intro hline
      exact hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay hline)
  have h2 : (ObsSet X).Infinite ↔ HasArithRay (ObsSet X) := by
    constructor
    · intro hinf
      exact hasArithLine_imp_hasArithRay (h1.mp hinf)
    · exact hasArithRay_imp_infinite
  exact ⟨h1, h2⟩

/-- Unified Part A Decidability Theorem for Arithmetic Rays (All Dimensions d = 1 + m):
    For any normalized arithmetic ray rayPt a0 M c (with M > 0 and ray disjoint from X):
    - If any projection fiber z'' admits two weights w0_1 < w0_2 in Lambda(z''),
      then the ray is NOT contained in Obs(X).
    - If every projection fiber z'' in Z has constant slope lam0(z'') with exact rational bounds [L, U],
      then containment of the entire infinite ray in Obs(X) is equivalent to the finite decidable
      rational-arithmetic condition across Z. -/
theorem ahs_q22_ray_decidability_summary {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (hM : 0 < M) (c : IntPt m)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X)
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z) :
    (∀ z'' w0_1 w0_2 wt1 wt2,
      InWeightPoly X c z'' w0_1 wt1 → InWeightPoly X c z'' w0_2 wt2 → w0_1 < w0_2 →
      ¬ ∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ∧
    (∀ (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
      (∀ (hc : c ∈ Z), (specs c hc).lam0 = 1 → (specs c hc).L = 0 ∧ (specs c hc).U = 0) →
      ((∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
        ∀ z'' (hz : z'' ∈ Z),
          if (specs z'' hz).lam0 = 0 then
            FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
          else if z'' = c then
            (specs z'' hz).lam0 = 1
          else
            MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U)) := by
  refine ⟨fun z'' w0_1 w0_2 wt1 wt2 h1 h2 hlt =>
    growing_fiber_breaks_ray X a0 M hM c z'' w0_1 w0_2 wt1 wt2 h1 h2 hlt,
    fun specs hclean =>
    constant_slope_ray_iff X a0 M c hray_not_X Z hZ_cover specs hclean⟩

/-- Concrete 4D Width-2 Witness: 2 * Delta_4 is lattice-convex and has infinitely many observers
    certified by the bi-infinite arithmetic line (k, 1, 1, 1). -/
theorem ahs_q22_width2_4d_witness :
    IsLatticeConvex twoDelta4 ∧ HasArithLine (ObsSet twoDelta4) ∧ (ObsSet twoDelta4).Infinite :=
  ⟨twoDelta4_latticeConvex, twoDelta4_arith_line, twoDelta4_infinite_obs⟩

end AHSQ22
