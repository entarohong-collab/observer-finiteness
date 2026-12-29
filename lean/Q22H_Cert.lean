module

public import Q22K_Final

@[expose] public section


/-!
# Theorem 1.1 without hypotheses, and finite certificates for both answers of Question 22

* `ahs_q22_theorem_1_1`: `Obs(X)` is infinite iff it contains an arithmetic line iff it contains
  an arithmetic ray (no hypotheses; Khinchin's flatness theorem is proved in `Q22K_Flat`).
* `obs_finite_iff_cert`: for lattice-convex `X`, `Obs(X)` is finite iff there is a finite set
  `O` of observers whose cones `C_q = q + cone(q - X)` cover `ℤ^d \ X`.  This is the invariant
  behind the observer enumeration of Averkov and Schymura: a point of `C_q \ {q}` is never an
  observer, and every non-observer outside `X` lies in the cone of some observer.
-/

namespace AHSQ22

open scoped BigOperators

/-- **Theorem 1.1** (all dimensions, no hypotheses). -/
theorem ahs_q22_theorem_1_1 {d : ℕ} (X : Finset (IntPt d)) :
    ((ObsSet X).Infinite ↔ HasArithLine (ObsSet X)) ∧
    ((ObsSet X).Infinite ↔ HasArithRay (ObsSet X)) :=
  ⟨⟨arith_line_of_infinite_obs X,
      fun h => hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay h)⟩,
    ⟨fun h => hasArithLine_imp_hasArithRay (arith_line_of_infinite_obs X h),
      hasArithRay_imp_infinite⟩⟩

variable {d : ℕ}

/-- `y ∈ C_q = q + cone(q - X)`. -/
def InObsCone (X : Finset (IntPt d)) (q y : IntPt d) : Prop :=
  ∃ μ : IntPt d → ℝ, (∀ x ∈ X, 0 ≤ μ x) ∧
    ∀ i, (y i : ℝ) - q i = ∑ x ∈ X, μ x * ((q i : ℝ) - x i)

lemma inObsCone_self (X : Finset (IntPt d)) (q : IntPt d) : InObsCone X q q :=
  ⟨0, fun _ _ => le_refl 0, fun i => by simp⟩

lemma inObsCone_trans {X : Finset (IntPt d)} {q z y : IntPt d} (h1 : InObsCone X z y)
    (h2 : InObsCone X q z) : InObsCone X q y := by
  obtain ⟨μ, hμ0, hμ⟩ := h1
  obtain ⟨ν, hν0, hν⟩ := h2
  refine ⟨fun x => (∑ x' ∈ X, μ x') * ν x + μ x + ν x, fun x hx =>
    add_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg hμ0) (hν0 x hx)) (hμ0 x hx)) (hν0 x hx),
    fun i => ?_⟩
  have e1 := hμ i
  have e2 := hν i
  have e3 : ∑ x ∈ X, μ x * ((z i : ℝ) - x i) =
      (∑ x ∈ X, μ x) * ((z i : ℝ) - q i) + ∑ x ∈ X, μ x * ((q i : ℝ) - x i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e4 : ∑ x ∈ X, ((∑ x' ∈ X, μ x') * ν x + μ x + ν x) * ((q i : ℝ) - x i) =
      (∑ x' ∈ X, μ x') * ∑ x ∈ X, ν x * ((q i : ℝ) - x i) +
        ∑ x ∈ X, μ x * ((q i : ℝ) - x i) + ∑ x ∈ X, ν x * ((q i : ℝ) - x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e4, ← e2]
  linarith

/-- A point of `C_q \ {q}` is not an observer (if `q ∉ X`). -/
lemma not_isObserver_of_inObsCone {X : Finset (IntPt d)} {q y : IntPt d} (hqX : q ∉ X)
    (hqy : q ≠ y) (h : InObsCone X q y) : ¬ IsObserver X y := by
  rintro ⟨hyX, hy⟩
  obtain ⟨μ, hμ0, hμ⟩ := h
  set S := ∑ x ∈ X, μ x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg hμ0
  have hpos : (0 : ℝ) < 1 + S := by linarith
  have hq_in : InConvHull ((insert y X).image coePt) (coePt q) := by
    rw [inConvHull_insert_iff X y hyX]
    refine ⟨1 / (1 + S), fun x => μ x / (1 + S), by positivity,
      fun x hx => div_nonneg (hμ0 x hx) hpos.le, ?_, fun i => ?_⟩
    · rw [← Finset.sum_div, ← add_div, ← hS, div_self hpos.ne']
    · have h2 : ∑ x ∈ X, μ x * ((q i : ℝ) - x i) = S * q i - ∑ x ∈ X, μ x * x i := by
        rw [hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have h3 : ∑ x ∈ X, μ x / (1 + S) * (x i : ℝ) = (∑ x ∈ X, μ x * x i) / (1 + S) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h3, div_mul_eq_mul_div, one_mul, ← add_div, div_eq_iff hpos.ne']
      simp only [coePt]
      linear_combination hμ i + h2
  have := hy q hq_in
  rcases Finset.mem_insert.1 this with h | h
  · exact hqy h
  · exact hqX h

/-- Integer points of `conv(S)`. -/
def latPts (S : Finset (IntPt d)) : Set (IntPt d) :=
  {u | coePt u ∈ convexHull ℝ (↑(S.image coePt) : Set (RealPt d))}

lemma mem_hull_of_weights (X : Finset (IntPt d)) (c : IntPt d → ℝ) (hc0 : ∀ x ∈ X, 0 ≤ c x)
    (hc1 : ∑ x ∈ X, c x = 1) (z : RealPt d) (hz : ∀ i, ∑ x ∈ X, c x * (x i : ℝ) = z i) :
    z ∈ convexHull ℝ (↑(X.image coePt) : Set (RealPt d)) := by
  have hzeq : z = ∑ x ∈ X, c x • coePt x := by
    ext i
    rw [Finset.sum_apply, ← hz i]
    simp [coePt]
  rw [hzeq]
  exact (convex_convexHull ℝ _).sum_mem hc0 hc1 fun x hx =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem coePt hx))

lemma latPts_finite (S : Finset (IntPt d)) : (latPts S).Finite := by
  classical
  let B : ℝ := ∑ p ∈ S.image coePt, ∑ j, |p j|
  refine (finite_box d B).subset fun u hu => ?_
  have hu' := (inConvHull_iff_mem_convexHull _ _).2 hu
  obtain ⟨w, hw0, hw1, hwz⟩ := hu'
  intro k
  have hk := hwz k
  simp only [coePt] at hk
  rw [← hk]
  calc |∑ p ∈ S.image coePt, w p * p k| ≤ ∑ p ∈ S.image coePt, |w p * p k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S.image coePt, |p k| := Finset.sum_le_sum fun p hp => by
        rw [abs_mul, abs_of_nonneg (hw0 p hp)]
        have hle : w p ≤ 1 := (Finset.single_le_sum hw0 hp).trans hw1.le
        nlinarith [abs_nonneg (p k)]
    _ ≤ B := Finset.sum_le_sum fun p _ =>
        Finset.single_le_sum (f := fun j => |p j|) (fun j _ => abs_nonneg (p j)) (Finset.mem_univ k)

/-- Every non-observer outside a lattice-convex `X` lies in the cone `C_q` of an observer
`q ≠ y`.  Descent on the number of integer points of `conv(X ∪ {y})`. -/
theorem exists_observer_cone {X : Finset (IntPt d)} (hX : IsLatticeConvex X) :
    ∀ y : IntPt d, y ∉ X → ¬ IsObserver X y →
      ∃ q, IsObserver X q ∧ q ≠ y ∧ InObsCone X q y := by
  classical
  suffices H : ∀ n : ℕ, ∀ y : IntPt d, (latPts (insert y X)).ncard = n → y ∉ X →
      ¬ IsObserver X y → ∃ q, IsObserver X q ∧ q ≠ y ∧ InObsCone X q y from
    fun y => H _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hyX hnobs
  obtain ⟨z, hz, hzn⟩ : ∃ z, InConvHull ((insert y X).image coePt) (coePt z) ∧
      z ∉ insert y X := by
    by_contra hcon
    push Not at hcon
    exact hnobs ⟨hyX, fun z hz => hcon z hz⟩
  have hzy : z ≠ y := fun h => hzn (h ▸ Finset.mem_insert_self _ _)
  have hzX : z ∉ X := fun h => hzn (Finset.mem_insert_of_mem h)
  have hzhull := (inConvHull_iff_mem_convexHull _ _).1 hz
  rw [inConvHull_insert_iff X y hyX] at hz
  obtain ⟨w0, w, hw0, hw, hw1, hwz⟩ := hz
  have hsumw : ∑ x ∈ X, w x = 1 - w0 := by linarith
  have hw0pos : 0 < w0 := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hzX
      apply hX z
      rw [inConvHull_iff_mem_convexHull]
      refine mem_hull_of_weights X w hw (by rw [hsumw, ← h, sub_zero]) _ fun i => ?_
      have := hwz i
      rw [← h, zero_mul, zero_add] at this
      exact this
  have hw0lt : w0 < 1 := by
    by_contra hge
    push Not at hge
    have hzero : ∀ x ∈ X, w x = 0 := by
      have hs0 : ∑ x ∈ X, w x = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg hw)
      exact (Finset.sum_eq_zero_iff_of_nonneg hw).1 hs0
    have hw01 : w0 = 1 := by
      have : ∑ x ∈ X, w x = 0 := Finset.sum_eq_zero hzero
      linarith
    apply hzy
    apply coePt_injective
    ext i
    have := hwz i
    rw [Finset.sum_eq_zero (fun x hx => by rw [hzero x hx, zero_mul]), hw01, one_mul,
      add_zero] at this
    simp only [coePt]
    exact this.symm
  have hcone_yz : InObsCone X z y := by
    refine ⟨fun x => w x / w0, fun x hx => div_nonneg (hw x hx) hw0pos.le, fun i => ?_⟩
    have h1 := hwz i
    have h2 : ∑ x ∈ X, w x / w0 * ((z i : ℝ) - x i) =
        ((∑ x ∈ X, w x) * z i - ∑ x ∈ X, w x * x i) / w0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by field_simp
    rw [h2, hsumw, eq_div_iff hw0pos.ne']
    simp only [coePt] at h1
    linear_combination h1
  by_cases hzobs : IsObserver X z
  · exact ⟨z, hzobs, hzy, hcone_yz⟩
  · have hsub : latPts (insert z X) ⊆ latPts (insert y X) := by
      intro u hu
      have hsub' : (↑((insert z X).image coePt) : Set (RealPt d)) ⊆
          convexHull ℝ (↑((insert y X).image coePt) : Set (RealPt d)) := by
        intro p hp
        simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq,
          Set.mem_insert_iff] at hp
        rcases hp with rfl | hp
        · exact hzhull
        · exact subset_convexHull ℝ _ (by
            simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq]
            exact Set.mem_insert_of_mem _ hp)
      exact convexHull_min hsub' (convex_convexHull ℝ _) hu
    have hyn : y ∉ latPts (insert z X) := by
      intro hy
      have hy' := (inConvHull_iff_mem_convexHull _ _).2 hy
      rw [inConvHull_insert_iff X z hzX] at hy'
      obtain ⟨t, v, ht0, hv0, hv1, hvy⟩ := hy'
      have hsumv : ∑ x ∈ X, v x = 1 - t := by linarith
      have ht1 : t ≤ 1 := by linarith [Finset.sum_nonneg hv0]
      have hden : 0 < 1 - w0 * t := by nlinarith
      apply hzX
      apply hX z
      rw [inConvHull_iff_mem_convexHull]
      refine mem_hull_of_weights X (fun x => (w0 * v x + w x) / (1 - w0 * t))
        (fun x hx => div_nonneg (add_nonneg (mul_nonneg hw0 (hv0 x hx)) (hw x hx)) hden.le)
        ?_ _ fun i => ?_
      · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, hsumw,
          div_eq_one_iff_eq hden.ne']
        ring
      · have hz1 := hwz i
        have hy1 := hvy i
        simp only [coePt] at hz1 hy1 ⊢
        have h3 : ∑ x ∈ X, (w0 * v x + w x) / (1 - w0 * t) * (x i : ℝ) =
            (w0 * ∑ x ∈ X, v x * x i + ∑ x ∈ X, w x * x i) / (1 - w0 * t) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h3, div_eq_iff hden.ne']
        linear_combination hz1 + w0 * hy1
    have hyin : y ∈ latPts (insert y X) :=
      subset_convexHull ℝ _ (by
        simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq]
        exact Set.mem_insert _ _)
    have hlt : (latPts (insert z X)).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).2 ⟨y, hyin, hyn⟩)
        (latPts_finite _)
    obtain ⟨q, hq, _, hqcone⟩ := ih _ hlt z rfl hzX hzobs
    refine ⟨q, hq, ?_, inObsCone_trans hcone_yz hqcone⟩
    rintro rfl
    exact hnobs hq

/-- **Certificate for finiteness.**  For lattice-convex `X`, `Obs(X)` is finite iff some finite
set of observers has cones covering `ℤ^d \ X`. -/
theorem obs_finite_iff_cert (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    (ObsSet X).Finite ↔ ∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
      ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  classical
  constructor
  · intro hfin
    refine ⟨hfin.toFinset, fun q hq => hfin.mem_toFinset.1 hq, fun y => ?_⟩
    by_cases hyX : y ∈ X
    · exact Or.inl hyX
    right
    by_cases hy : IsObserver X y
    · exact ⟨y, hfin.mem_toFinset.2 hy, inObsCone_self X y⟩
    · obtain ⟨q, hq, _, hc⟩ := exists_observer_cone hX y hyX hy
      exact ⟨q, hfin.mem_toFinset.2 hq, hc⟩
  · rintro ⟨O, hO, hcov⟩
    refine O.finite_toSet.subset fun y hy => ?_
    have hy' : IsObserver X y := hy
    rcases hcov y with hyX | ⟨q, hqO, hc⟩
    · exact absurd hyX hy'.1
    · by_cases hqy : q = y
      · subst hqy
        exact hqO
      · exact absurd hy' (not_isObserver_of_inObsCone (hO q hqO).1 hqy hc)

/-- **Both answers of Question 22 have finite certificates.**  For lattice-convex `X`:
`Obs(X)` is finite iff a finite set of observers has cones covering `ℤ^d \ X`, and infinite iff
it contains an arithmetic ray.  Exactly one of the two certificates exists. -/
theorem ahs_q22_certificates (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((ObsSet X).Finite ↔ ∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
      ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) ∧
    ((ObsSet X).Infinite ↔ ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) :=
  ⟨obs_finite_iff_cert X hX, (ahs_q22_theorem_1_1 X).2⟩

end AHSQ22
