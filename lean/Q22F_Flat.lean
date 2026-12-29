module

public import Q22F_Slice

@[expose] public section


/-!
# Width bounds for the slices (Lemmas 2.2, 2.3 and 3.1 of the paper, and their consequences)
-/

namespace AHSQ22

open scoped BigOperators

/-- Clearing denominators of a rational vector. -/
lemma exists_int_scale {n : Type*} [Fintype n] (q : n → ℚ) :
    ∃ (D : ℕ) (b : n → ℤ), 0 < D ∧ ∀ k, (b k : ℚ) = D * q k := by
  classical
  refine ⟨∏ k, (q k).den, fun k => (q k).num * (((∏ k', (q k').den) / (q k).den : ℕ) : ℤ),
    Finset.prod_pos (fun k _ => (q k).den_pos), fun k => ?_⟩
  have hdvd : (q k).den ∣ ∏ k', (q k').den := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hden : ((q k).den : ℚ) ≠ 0 := by exact_mod_cast (q k).den_nz
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden]
  conv_rhs => rw [← Rat.num_div_den (q k)]
  field_simp

lemma dotR_smul {d : ℕ} (a : ℝ) (u p : RealPt d) : dotR (a • u) p = a * dotR u p := by
  simp [dotR, Finset.mul_sum, mul_assoc]

/-- Real join of two real points. -/
def joinR {r m : ℕ} (p : RealPt r) (q : RealPt m) : RealPt (r + m) := Fin.addCases p q

lemma coePt_joinI {r m : ℕ} (a : IntPt r) (b : IntPt m) :
    coePt (joinI a b) = joinR (coePt a) (coePt b) := by
  funext i
  induction i using Fin.addCases with
  | left k => simp [coePt, joinI, joinR]
  | right j => simp [coePt, joinI, joinR]

section Verts

variable {r m : ℕ} {Y : Finset (IntPt (r + m))}

/-- A bounded set of integral `(u, u·ȳ)` with `u ≠ 0` puts only finitely many observers in play. -/
theorem finite_of_bounded_rel (hmin : HMin Y) (S : Set (IntPt r)) (K : ℝ)
    (h : ∀ yb ∈ S, yb ∈ Omega Y ∧ ∃ u : IntPt r, u ≠ 0 ∧ (∀ k, |(u k : ℝ)| ≤ K) ∧
      |(dotI u yb : ℝ)| ≤ K) :
    S.Finite := by
  classical
  let N : ℤ := ⌈K⌉
  have bound : ∀ z : ℤ, |(z : ℝ)| ≤ K → -N ≤ z ∧ z ≤ N := by
    intro z hz
    have h1 := abs_le.mp hz
    have hK : K ≤ (N : ℝ) := Int.le_ceil K
    constructor
    · have : (-(N : ℝ)) ≤ (z : ℝ) := by linarith
      exact_mod_cast this
    · have : (z : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
  let U : Finset (IntPt r) := (Fintype.piFinset fun _ => Finset.Icc (-N) N).filter (· ≠ 0)
  let Cs : Finset ℤ := Finset.Icc (-N) N
  have hsub : S ⊆ ⋃ u ∈ (U : Set (IntPt r)), ⋃ c ∈ (Cs : Set ℤ),
      {yb | yb ∈ Omega Y ∧ dotI u yb = c} := by
    intro yb hyb
    obtain ⟨hΩ, u, hu, hk, hd⟩ := h yb hyb
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, exists_prop]
    refine ⟨u, ?_, dotI u yb, ?_, hΩ, rfl⟩
    · simp only [U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun k => bound _ (hk k), hu⟩
    · simp only [Cs, Finset.mem_Icc]
      exact bound _ hd
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet U) (fun u hu => ?_)
  refine Set.Finite.biUnion (Finset.finite_toSet Cs) (fun c _ => ?_)
  exact hmin u (Finset.mem_filter.mp hu).2 c

variable {z'' : IntPt m} (V : SliceVerts Y z'')

namespace SliceVerts

/-- The base vertex index. -/
def i0 : Fin V.s := ⟨0, V.hs⟩

/-- Rational points `c_i = Σ_x w^{(i)}_x x'`. -/
def cQ (i : Fin V.s) : RatPt r := fun k => ∑ x ∈ Y, V.cw i x * (splitL x k : ℚ)

/-- Real points `c_i`. -/
def c (i : Fin V.s) : RealPt r := fun k => ((V.cQ i k : ℚ) : ℝ)

/-- Real apex weights `λ_i`. -/
def lamR (i : Fin V.s) : ℝ := (V.lam i : ℝ)

lemma c_apply (i : Fin V.s) (k : Fin r) :
    V.c i k = ∑ x ∈ Y, (V.cw i x : ℝ) * (splitL x k : ℝ) := by
  simp [c, cQ]

/-- The vertex relation subspace `V_{z''}`, as a predicate. -/
def VRel (u : RealPt r) (α : ℝ) : Prop :=
  ∀ i j, dotR u (V.c i) + α * V.lamR i = dotR u (V.c j) + α * V.lamR j

lemma relVal_vertex (u : RealPt r) (α : ℝ) (i : Fin V.s) :
    ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) + (V.lam i : ℝ) * α =
      dotR u (V.c i) + α * V.lamR i := by
  have h : ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) = dotR u (V.c i) := by
    simp only [dotR, c_apply, coePt, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, lamR]
  ring

lemma relVal_decomp (u : RealPt r) (α w0 : ℝ) (wt : IntPt (r + m) → ℝ) (μ : Fin V.s → ℝ)
    (h0 : w0 = ∑ i, μ i * (V.lam i : ℝ)) (hx : ∀ x ∈ Y, wt x = ∑ i, μ i * (V.cw i x : ℝ)) :
    ∑ x ∈ Y, wt x * dotR u (coePt (splitL x)) + w0 * α =
      ∑ i, μ i * (dotR u (V.c i) + α * V.lamR i) := by
  have e : ∀ i, dotR u (V.c i) + α * V.lamR i =
      ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) + (V.lam i : ℝ) * α :=
    fun i => (V.relVal_vertex u α i).symm
  simp only [e, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl (fun x hxY => by rw [hx x hxY])]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  · rw [h0, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma isRelR_of_VRel {u : RealPt r} {α : ℝ} (h : V.VRel u α) :
    IsRelR Y z'' u α (dotR u (V.c V.i0) + α * V.lamR V.i0) := by
  intro w0 wt hf
  obtain ⟨μ, hμ0, hμ1, h0, hx⟩ := V.decomp w0 wt hf
  rw [V.relVal_decomp u α w0 wt μ h0 hx]
  rw [Finset.sum_congr rfl (fun i _ => by rw [h i V.i0]), ← Finset.sum_mul, hμ1, one_mul]

lemma VRel_of_isRelR {u : RealPt r} {α γ : ℝ} (h : IsRelR Y z'' u α γ) : V.VRel u α := by
  have hv : ∀ i, dotR u (V.c i) + α * V.lamR i = γ := by
    intro i
    rw [← V.relVal_vertex u α i]
    exact h _ _ (V.feas i)
  intro i j
  rw [hv i, hv j]

lemma VRel_smul {u : RealPt r} {α : ℝ} (h : V.VRel u α) (a : ℝ) : V.VRel (a • u) (a * α) := by
  intro i j
  have := h i j
  rw [dotR_smul, dotR_smul]
  linear_combination a * this

lemma translate_iff : Translate Y z'' ↔ ∀ i j, V.lam i = V.lam j := by
  constructor
  · rintro ⟨l0, hl⟩ i j
    have hi := hl _ _ (V.feas i)
    have hj := hl _ _ (V.feas j)
    exact_mod_cast hi.trans hj.symm
  · intro h
    refine ⟨(V.lam V.i0 : ℝ), fun w0 wt hf => ?_⟩
    obtain ⟨μ, hμ0, hμ1, h0, hx⟩ := V.decomp w0 wt hf
    rw [h0, Finset.sum_congr rfl (fun i _ => by rw [h i V.i0]), ← Finset.sum_mul, hμ1, one_mul]

/-- The rational matrix whose real kernel is the vertex relation space. -/
def N (i : Fin V.s) (j : Option (Fin r)) : ℚ :=
  Option.elim j (V.lam i - V.lam V.i0) (fun k => V.cQ i k - V.cQ V.i0 k)

lemma ker_eq (θ : Option (Fin r) → ℝ) (i : Fin V.s) :
    ∑ j, (V.N i j : ℝ) * θ j =
      (dotR (fun k => θ (some k)) (V.c i) + θ none * V.lamR i) -
        (dotR (fun k => θ (some k)) (V.c V.i0) + θ none * V.lamR V.i0) := by
  rw [Fintype.sum_option]
  simp only [N, Option.elim, Rat.cast_sub, dotR, c, lamR]
  rw [show ∑ k : Fin r, ((V.cQ i k : ℝ) - (V.cQ V.i0 k : ℝ)) * θ (some k) =
      ∑ k, θ (some k) * (V.cQ i k : ℝ) - ∑ k, θ (some k) * (V.cQ V.i0 k : ℝ) by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring]
  ring

lemma VRel_iff_ker (θ : Option (Fin r) → ℝ) :
    V.VRel (fun k => θ (some k)) (θ none) ↔ ∀ i, ∑ j, (V.N i j : ℝ) * θ j = 0 := by
  constructor
  · intro h i
    rw [V.ker_eq, h i V.i0, sub_self]
  · intro h i j
    have hi := h i
    have hj := h j
    rw [V.ker_eq] at hi hj
    linarith

/-- A nonzero real relation yields a nonzero integral relation direction (non-translate case). -/
lemma exists_intRel_of_VRel (hnt : ¬Translate Y z'') {u : RealPt r} {α : ℝ} (h : V.VRel u α)
    (hne : u ≠ 0 ∨ α ≠ 0) : ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b := by
  classical
  let θ : Option (Fin r) → ℝ := fun j => Option.elim j α u
  have hθ : θ ≠ 0 := by
    intro h0
    rcases hne with hu | hα
    · exact hu (funext fun k => congrFun h0 (some k))
    · exact hα (congrFun h0 none)
  have hker : ∀ i, ∑ j, (V.N i j : ℝ) * θ j = 0 := (V.VRel_iff_ker θ).mp h
  obtain ⟨q, hq, hqker⟩ := exists_rat_ker_of_real_ker V.N θ hθ hker
  have hqR : ∀ i, ∑ j, (V.N i j : ℝ) * castQ q j = 0 := by
    intro i
    have := hqker i
    have h' : ((∑ j, V.N i j * q j : ℚ) : ℝ) = 0 := by rw [this]; simp
    push_cast at h'
    simpa [castQ] using h'
  have hVq : V.VRel (fun k => castQ q (some k)) (castQ q none) := (V.VRel_iff_ker _).mpr hqR
  by_cases hq0 : (fun k => q (some k)) = 0
  · exfalso
    have hnone : q none ≠ 0 := by
      intro hn
      apply hq
      funext j
      rcases j with _ | k
      · exact hn
      · exact congrFun hq0 k
    have hz : (fun k => castQ q (some k)) = (0 : RealPt r) := by
      funext k
      have := congrFun hq0 k
      simp [castQ, this]
    rw [hz] at hVq
    apply hnt
    exact translate_of_isRelR_zero (V.isRelR_of_VRel hVq) (by simpa [castQ] using hnone)
  · obtain ⟨D, b, hD, hb⟩ := exists_int_scale (fun k => q (some k))
    refine ⟨b, ?_, ?_⟩
    · intro hb0
      apply hq0
      funext k
      have := hb k
      rw [hb0] at this
      simp only [Pi.zero_apply, Int.cast_zero] at this
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      simpa [hDq] using this.symm
    · have hcb : coePt b = (D : ℝ) • (fun k => castQ q (some k)) := by
        funext k
        have := hb k
        have h' : ((b k : ℚ) : ℝ) = ((D * q (some k) : ℚ) : ℝ) := by rw [this]
        push_cast at h'
        simpa [coePt, castQ] using h'
      have := V.isRelR_of_VRel (V.VRel_smul hVq (D : ℝ))
      rw [← hcb] at this
      exact ⟨_, _, this⟩

/-- Slice points `λ_i ȳ + c_i`. -/
noncomputable def slicePts (yb : IntPt r) : Finset (RealPt r) :=
  Finset.univ.image (fun i : Fin V.s => fun k => V.lamR i * (yb k : ℝ) + V.c i k)

/-- Lattice points of a slice of `conv(Y ∪ {(ȳ,0)})` lie in `Y ∪ {(ȳ,0)}` when `(ȳ,0)` observes `Y`. -/
lemma cover (yb : IntPt r) (hobs : IsObserver Y (joinI yb 0)) (z' : IntPt r)
    (hz : InConvHull (V.slicePts yb) (coePt z')) : joinI z' z'' ∈ insert (joinI yb 0) Y := by
  classical
  let T := (insert (joinI yb 0) Y).image coePt
  let K := convexHull ℝ (T : Set (RealPt (r + m)))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  let φ : RealPt r → RealPt (r + m) := fun p => joinR p (coePt z'')
  have hconv : Convex ℝ {p | φ p ∈ K} := by
    intro x hx y hy a b ha hb hab
    show φ (a • x + b • y) ∈ K
    have e : φ (a • x + b • y) = a • φ x + b • φ y := by
      funext i
      induction i using Fin.addCases with
      | left k => simp [φ, joinR]
      | right j =>
        simp only [φ, joinR, Fin.addCases_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    rw [e]
    exact hK hx hy ha hb hab
  have hpts : (V.slicePts yb : Set (RealPt r)) ⊆ {p | φ p ∈ K} := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    show φ _ ∈ convexHull ℝ (((insert (joinI yb 0) Y).image coePt : Finset (RealPt (r + m))) :
      Set (RealPt (r + m)))
    rw [← inConvHull_iff_mem_convexHull, inConvHull_insert_iff Y _ hobs.1]
    refine ⟨V.lamR i, fun x => (V.cw i x : ℝ), (V.feas i).1, (V.feas i).2.1, (V.feas i).2.2.1,
      fun idx => ?_⟩
    induction idx using Fin.addCases with
    | left k =>
      simp only [φ, joinR, Fin.addCases_left, joinI]
      rw [V.c_apply]
      simp [splitL]
    | right j =>
      simp only [φ, joinR, Fin.addCases_right, joinI, coePt, Pi.zero_apply, Int.cast_zero,
        mul_zero, zero_add]
      have := (V.feas i).2.2.2 j
      simpa [splitR] using this
  have hz' : coePt z' ∈ convexHull ℝ (V.slicePts yb : Set (RealPt r)) :=
    (inConvHull_iff_mem_convexHull _ _).mp hz
  have hmemK : φ (coePt z') ∈ K := convexHull_min hpts hconv hz'
  have hmem : InConvHull T (coePt (joinI z' z'')) := by
    rw [coePt_joinI, inConvHull_iff_mem_convexHull]
    exact hmemK
  exact hobs.2 _ hmem

/-- Flatness with few interior points and the width lower bound, applied to a slice. -/
theorem flat (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ u : IntPt r, u ≠ 0 ∧ ∃ (u' : RealPt r) (α' : ℝ),
      V.VRel u' α' ∧ (∀ k, |(u k : ℝ) - u' k| ≤ C) ∧ |(dotI u yb : ℝ) - α'| ≤ C := by
  classical
  obtain ⟨η, hη, heta⟩ := eta_inequality V.hs V.lamR V.c
  let N0 : ℕ := Y.card + 1
  have hC0 : 0 ≤ ((N0 : ℝ) + 1) * F := mul_nonneg (by positivity) hF.1
  refine ⟨((N0 : ℝ) + 1) * F / η, div_nonneg hC0 hη.le, fun yb hyb => ?_⟩
  let f : Fin V.s → RealPt r := fun i => fun k => V.lamR i * (yb k : ℝ) + V.c i k
  have hne : (Finset.univ : Finset (Fin V.s)).Nonempty := ⟨V.i0, Finset.mem_univ _⟩
  have hS : (V.slicePts yb).Nonempty := hne.image f
  let Ecov : Finset (IntPt r) := insert yb (Y.image splitL)
  have hcard : Ecov.card ≤ N0 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  have hcov : ∀ z : IntPt r, InOpenConv (V.slicePts yb) (coePt z) → z ∈ Ecov := by
    intro z hz
    have hm := V.cover yb hyb z (inConvHull_of_inOpenConv hz)
    rcases Finset.mem_insert.mp hm with h | h
    · have := congrArg splitL h
      rw [splitL_joinI, splitL_joinI] at this
      exact Finset.mem_insert.mpr (Or.inl this)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h, splitL_joinI _ _⟩)
  obtain ⟨u, hu0, hw⟩ := multi_point_flatness hr hF (V.slicePts yb) hS Ecov hcard hcov
  let v := pairEuc (coePt u) (dotI u yb : ℝ)
  have hpt : ∀ i, dotIR u (f i) = paramEval V.lamR V.c v i := by
    intro i
    rw [paramEval_pairEuc]
    have e1 : dotIR u (f i) = ∑ k, (u k : ℝ) * V.c i k +
        (∑ k, (u k : ℝ) * (yb k : ℝ)) * V.lamR i := by
      simp only [dotIR, f, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    have e2 : ((dotI u yb : ℤ) : ℝ) = ∑ k, (u k : ℝ) * (yb k : ℝ) := by simp [dotI]
    rw [e1, e2]
    simp [dotR, coePt]
  have hsup : (V.slicePts yb).sup' hS (dotIR u) =
      Finset.univ.sup' hne (paramEval V.lamR V.c v) := by
    simp only [slicePts]
    rw [Finset.sup'_image]
    exact Finset.sup'_congr _ rfl (fun i _ => hpt i)
  have hinf : (V.slicePts yb).inf' hS (dotIR u) =
      Finset.univ.inf' hne (paramEval V.lamR V.c v) := by
    simp only [slicePts]
    rw [Finset.inf'_image]
    exact Finset.inf'_congr _ rfl (fun i _ => hpt i)
  have hpw : polyWidth (V.slicePts yb) hS u = paramSpan V.hs V.lamR V.c v := by
    show (V.slicePts yb).sup' hS (dotIR u) - (V.slicePts yb).inf' hS (dotIR u) =
      Finset.univ.sup' hne (paramEval V.lamR V.c v) - Finset.univ.inf' hne (paramEval V.lamR V.c v)
    rw [hsup, hinf]
  let W := relSubspace V.lamR V.c
  let vp := W.starProjection v
  let vq := Wᗮ.starProjection v
  have hdec : vp + vq = v := Submodule.starProjection_add_starProjection_orthogonal v
  have hq : ‖vq‖ ≤ ((N0 : ℝ) + 1) * F / η := by
    rw [le_div_iff₀ hη]
    have := heta v
    rw [← hpw] at this
    linarith
  have hcoord : ∀ i, v i = vp i + vq i := by
    intro i
    rw [← hdec]
    rfl
  have habs : ∀ i, |vq i| ≤ ((N0 : ℝ) + 1) * F / η := by
    intro i
    have := PiLp.norm_apply_le vq i
    rw [Real.norm_eq_abs] at this
    exact this.trans hq
  have hvp : vp ∈ W := Submodule.starProjection_apply_mem W v
  refine ⟨u, hu0, fun k => vp (Fin.castSucc k), vp (Fin.last r), ?_, fun k => ?_, ?_⟩
  · intro i j
    have := hvp i j
    simpa [paramEval, dotR, mul_comm] using this
  · have h1 := hcoord (Fin.castSucc k)
    have h2 : v (Fin.castSucc k) = (u k : ℝ) := by simp [v, pairEuc, coePt]
    rw [h2] at h1
    rw [h1, add_sub_cancel_left]
    exact habs _
  · have h1 := hcoord (Fin.last r)
    have h2 : v (Fin.last r) = (dotI u yb : ℝ) := by simp [v, pairEuc]
    rw [h2] at h1
    rw [h1, add_sub_cancel_left]
    exact habs _

/-- Lemma 3.1: the relation space of every slice is nonzero. -/
theorem exists_nontrivial_VRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) : ∃ u α, V.VRel u α ∧ (u ≠ 0 ∨ α ≠ 0) := by
  by_contra h
  push Not at h
  obtain ⟨C, _, hflat⟩ := V.flat hr hF
  apply hΩ
  apply finite_of_bounded_rel hmin (Omega Y) C
  intro yb hyb
  refine ⟨hyb, ?_⟩
  obtain ⟨u, hu, u', α', hv, h1, h2⟩ := hflat yb hyb
  obtain ⟨rfl, rfl⟩ := h u' α' hv
  exact ⟨u, hu, fun k => by simpa using h1 k, by simpa using h2⟩

include V in
/-- Every non-translate slice has a nonzero integral relation direction. -/
theorem exists_intRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) (hnt : ¬Translate Y z'') : ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b := by
  obtain ⟨u, α, hv, hne⟩ := V.exists_nontrivial_VRel hr hF hmin hΩ
  exact V.exists_intRel_of_VRel hnt hv hne

include V in
/-- Rank one: every real relation is a multiple of a fixed integral one. -/
theorem rank1_line (hnt : ¬Translate Y z'') (h1 : Rank1 Y z'') {u : IntPt r} (hu : u ≠ 0)
    {αu γu : ℝ} (hrelu : IsRelR Y z'' (coePt u) αu γu) {u' : RealPt r} {α' γ' : ℝ}
    (hrel' : IsRelR Y z'' u' α' γ') : ∃ t : ℝ, (∀ k, u' k = t * u k) ∧ α' = t * αu := by
  classical
  have hnu : 0 < dotR (coePt u) (coePt u) := by
    rw [dotR_coePt]
    obtain ⟨k0, hk0⟩ : ∃ k0, u k0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    have : 0 < dotI u u := by
      apply lt_of_lt_of_le (mul_self_pos.mpr hk0)
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ k0)
    exact_mod_cast this
  let t : ℝ := dotR u' (coePt u) / dotR (coePt u) (coePt u)
  let u'' : RealPt r := (1 : ℝ) • u' + (-t) • coePt u
  let α'' : ℝ := 1 * α' + (-t) * αu
  have hrel'' : IsRelR Y z'' u'' α'' (1 * γ' + (-t) * γu) := isRelR_lin hrel' hrelu 1 (-t)
  have horth : dotR u'' (coePt u) = 0 := by
    simp only [u'', dotR_lin, t]
    field_simp
    ring
  by_cases hz : u'' = 0
  · have hα : α'' = 0 := by
      by_contra hα
      rw [hz] at hrel''
      exact hnt (translate_of_isRelR_zero hrel'' hα)
    refine ⟨t, fun k => ?_, ?_⟩
    · have := congrFun hz k
      simp only [u'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply,
        coePt] at this
      linarith
    · simp only [α''] at hα
      linarith
  · exfalso
    let N' : Fin V.s ⊕ Unit → Option (Fin r) → ℚ := fun ρ j =>
      Sum.elim (fun i => V.N i j) (fun _ => Option.elim j 0 (fun k => (u k : ℚ))) ρ
    let θ : Option (Fin r) → ℝ := fun j => Option.elim j α'' u''
    have hθ : θ ≠ 0 := by
      intro h0
      exact hz (funext fun k => congrFun h0 (some k))
    have hVθ : V.VRel (fun k => θ (some k)) (θ none) := V.VRel_of_isRelR hrel''
    have hker : ∀ ρ, ∑ j, (N' ρ j : ℝ) * θ j = 0 := by
      intro ρ
      rcases ρ with i | _
      · exact (V.VRel_iff_ker θ).mp hVθ i
      · rw [Fintype.sum_option]
        simp only [N', Sum.elim_inr, Option.elim, Rat.cast_zero, zero_mul, zero_add,
          Rat.cast_intCast]
        rw [← horth]
        simp only [dotR, coePt, θ, Option.elim]
        apply Finset.sum_congr rfl
        intro k _
        ring
    obtain ⟨q, hq, hqker⟩ := exists_rat_ker_of_real_ker N' θ hθ hker
    have hqR : ∀ i, ∑ j, (V.N i j : ℝ) * castQ q j = 0 := by
      intro i
      have := hqker (Sum.inl i)
      have h' : ((∑ j, N' (Sum.inl i) j * q j : ℚ) : ℝ) = 0 := by rw [this]; simp
      push_cast at h'
      simpa [castQ, N'] using h'
    have horthq : ∑ k, (u k : ℚ) * q (some k) = 0 := by
      have := hqker (Sum.inr ())
      rw [Fintype.sum_option] at this
      simpa [N'] using this
    have hVq : V.VRel (fun k => castQ q (some k)) (castQ q none) := (V.VRel_iff_ker _).mpr hqR
    by_cases hq0 : (fun k => q (some k)) = 0
    · have hnone : q none ≠ 0 := by
        intro hn
        apply hq
        funext j
        rcases j with _ | k
        · exact hn
        · exact congrFun hq0 k
      have hzq : (fun k => castQ q (some k)) = (0 : RealPt r) := by
        funext k
        have := congrFun hq0 k
        simp [castQ, this]
      rw [hzq] at hVq
      exact hnt (translate_of_isRelR_zero (V.isRelR_of_VRel hVq) (by simpa [castQ] using hnone))
    · obtain ⟨D, b, hD, hb⟩ := exists_int_scale (fun k => q (some k))
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have hbne : b ≠ 0 := by
        intro hb0
        apply hq0
        funext k
        have := hb k
        rw [hb0] at this
        simp only [Pi.zero_apply, Int.cast_zero] at this
        simpa [hDq] using this.symm
      have hcb : coePt b = (D : ℝ) • (fun k => castQ q (some k)) := by
        funext k
        have := hb k
        have h' : ((b k : ℚ) : ℝ) = ((D * q (some k) : ℚ) : ℝ) := by rw [this]
        push_cast at h'
        simpa [coePt, castQ] using h'
      have hrelb : IntRel Y z'' b := by
        have := V.isRelR_of_VRel (V.VRel_smul hVq (D : ℝ))
        rw [← hcb] at this
        exact ⟨_, _, this⟩
      have hpar := h1 b u hrelb ⟨αu, γu, hrelu⟩
      have hdot : dotI b u = 0 := by
        have h' : ((dotI b u : ℤ) : ℚ) = D * ∑ k, (u k : ℚ) * q (some k) := by
          simp only [dotI, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [hb k]
          ring
        rw [horthq, mul_zero] at h'
        exact_mod_cast h'
      exact hbne (parallel_orth_eq_zero hpar hdot hu)

include V in
/-- The values `α, γ` of an integral relation of a non-translate slice are rational. -/
theorem rat_of_isRelR (hnt : ¬Translate Y z'') {b : IntPt r} {α γ : ℝ}
    (h : IsRelR Y z'' (coePt b) α γ) : ∃ αq γq : ℚ, α = αq ∧ γ = γq := by
  obtain ⟨i, j, hij⟩ : ∃ i j, V.lam i ≠ V.lam j := by
    by_contra hc
    push Not at hc
    exact hnt ((V.translate_iff).mpr hc)
  have hv := V.VRel_of_isRelR h i j
  let P : Fin V.s → ℚ := fun l => ∑ k, (b k : ℚ) * V.cQ l k
  have hP : ∀ l, dotR (coePt b) (V.c l) = (P l : ℝ) := by
    intro l
    simp [dotR, coePt, c, P]
  rw [hP, hP] at hv
  have hlam : (V.lam i : ℝ) - V.lam j ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hij
  have hα : α = ((P j - P i) / (V.lam i - V.lam j) : ℚ) := by
    push_cast
    rw [eq_div_iff hlam]
    simp only [lamR] at hv
    linarith
  refine ⟨(P j - P i) / (V.lam i - V.lam j), P i + ((P j - P i) / (V.lam i - V.lam j)) * V.lam i,
    hα, ?_⟩
  have hγ := h _ _ (V.feas i)
  rw [V.relVal_vertex, hP] at hγ
  rw [← hγ, Rat.cast_add, Rat.cast_mul, ← hα]
  simp [lamR]

include V in
/-- The apex weight of a translate slice is a rational constant. -/
theorem rat_of_translate (ht : Translate Y z'') :
    ∃ l0 : ℚ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = (l0 : ℝ) := by
  obtain ⟨l, hl⟩ := ht
  refine ⟨V.lam V.i0, fun w0 wt hf => ?_⟩
  rw [hl w0 wt hf, ← hl _ _ (V.feas V.i0)]

end SliceVerts

end Verts

end AHSQ22
