module

public import Q22F_Poly

@[expose] public section


/-!
# Slices of `conv(Y ∪ {(ȳ,0)})` and their relations (Section 3 of the paper)

Everything is phrased at the level of the feasible weights `(w₀, (w_x)_{x∈Y})` of a slice
`z''`; the finitely many rational vertices of the weight polytope (module `Q22F_Poly`)
enter only through the structure `SliceVerts`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### Convex hull bridge -/

lemma inConvHull_iff_mem_convexHull {d : ℕ} (S : Finset (RealPt d)) (z : RealPt d) :
    InConvHull S z ↔ z ∈ convexHull ℝ (S : Set (RealPt d)) := by
  rw [Finset.mem_convexHull]
  constructor
  · rintro ⟨w, hw0, hw1, hwc⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id]
    exact hwc i
  · rintro ⟨w, hw0, hw1, hwc⟩
    refine ⟨w, hw0, hw1, fun i => ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwc
    have := congrFun hwc i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id] using this

lemma castQ_injective {ι : Type*} : Function.Injective (castQ : (ι → ℚ) → ι → ℝ) := by
  intro q1 q2 h
  funext i
  have := congrFun h i
  simpa [castQ] using this

lemma dotR_lin {d : ℕ} (a1 a2 : ℝ) (u1 u2 p : RealPt d) :
    dotR (a1 • u1 + a2 • u2) p = a1 * dotR u1 p + a2 * dotR u2 p := by
  simp only [dotR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma dotR_coePt {d : ℕ} (b x : IntPt d) : dotR (coePt b) (coePt x) = (dotI b x : ℝ) := by
  simp [dotR, dotI, coePt]

lemma dotR_zero_left {d : ℕ} (p : RealPt d) : dotR 0 p = 0 := by
  simp [dotR]

section Slice

variable {r m : ℕ} (Y : Finset (IntPt (r + m)))

/-- Feasible weights `(w₀, w)` for the slice at height `z''`. -/
def Feas (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ) : Prop :=
  0 ≤ w0 ∧ (∀ x ∈ Y, 0 ≤ wt x) ∧ w0 + ∑ x ∈ Y, wt x = 1 ∧
    ∀ j : Fin m, ∑ x ∈ Y, wt x * (splitR x j : ℝ) = (z'' j : ℝ)

/-- The slice at height `z''` is nonempty. -/
def Feasible (z'' : IntPt m) : Prop := ∃ w0 wt, Feas Y z'' w0 wt

/-- Pure translate: the apex weight is constant on the feasible weights. -/
def Translate (z'' : IntPt m) : Prop := ∃ l0 : ℝ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = l0

/-- `(u, α)` is a relation of the slice with value `γ`: the affine functional is constant. -/
def IsRelR (z'' : IntPt m) (u : RealPt r) (α γ : ℝ) : Prop :=
  ∀ w0 wt, Feas Y z'' w0 wt → ∑ x ∈ Y, wt x * dotR u (coePt (splitL x)) + w0 * α = γ

/-- Integral relation directions `b` of the slice. -/
def IntRel (z'' : IntPt m) (b : IntPt r) : Prop := ∃ α γ : ℝ, IsRelR Y z'' (coePt b) α γ

/-- All `2 × 2` minors of `b, b'` vanish. -/
def Parallel (b b' : IntPt r) : Prop := ∀ i j, b i * b' j = b j * b' i

/-- All integral relation directions of the slice are pairwise parallel. -/
def Rank1 (z'' : IntPt m) : Prop :=
  ∀ b b', IntRel Y z'' b → IntRel Y z'' b' → Parallel b b'

variable {Y}

lemma Feas.wt_le_one {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (r + m) → ℝ}
    (h : Feas Y z'' w0 wt) : ∀ x ∈ Y, wt x ≤ 1 := by
  intro x hx
  have h1 : wt x ≤ ∑ y ∈ Y, wt y := Finset.single_le_sum (fun y hy => h.2.1 y hy) hx
  linarith [h.1, h.2.2.1]

lemma feas_zero_one : Feas Y (0 : IntPt m) 1 (fun _ => 0) := by
  refine ⟨zero_le_one, fun _ _ => le_refl 0, by simp, fun j => by simp⟩

lemma isRelR_lin {z'' : IntPt m} {u1 u2 : RealPt r} {α1 α2 γ1 γ2 : ℝ}
    (h1 : IsRelR Y z'' u1 α1 γ1) (h2 : IsRelR Y z'' u2 α2 γ2) (a1 a2 : ℝ) :
    IsRelR Y z'' (a1 • u1 + a2 • u2) (a1 * α1 + a2 * α2) (a1 * γ1 + a2 * γ2) := by
  intro w0 wt hf
  have e1 := h1 w0 wt hf
  have e2 := h2 w0 wt hf
  have hsum : ∑ x ∈ Y, wt x * dotR (a1 • u1 + a2 • u2) (coePt (splitL x)) =
      a1 * ∑ x ∈ Y, wt x * dotR u1 (coePt (splitL x)) +
        a2 * ∑ x ∈ Y, wt x * dotR u2 (coePt (splitL x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [dotR_lin]
    ring
  rw [hsum]
  linear_combination a1 * e1 + a2 * e2

lemma coePt_lin {d : ℕ} (n1 n2 : ℤ) (b1 b2 : IntPt d) :
    coePt (n1 • b1 + n2 • b2) = (n1 : ℝ) • coePt b1 + (n2 : ℝ) • coePt b2 := by
  funext i
  simp [coePt]

lemma intRel_lin {z'' : IntPt m} {b1 b2 : IntPt r} (h1 : IntRel Y z'' b1) (h2 : IntRel Y z'' b2)
    (n1 n2 : ℤ) : IntRel Y z'' (n1 • b1 + n2 • b2) := by
  obtain ⟨α1, γ1, e1⟩ := h1
  obtain ⟨α2, γ2, e2⟩ := h2
  refine ⟨(n1 : ℝ) * α1 + (n2 : ℝ) * α2, (n1 : ℝ) * γ1 + (n2 : ℝ) * γ2, ?_⟩
  rw [coePt_lin]
  exact isRelR_lin e1 e2 (n1 : ℝ) (n2 : ℝ)

lemma translate_of_isRelR_zero {z'' : IntPt m} {α γ : ℝ} (h : IsRelR Y z'' 0 α γ) (hα : α ≠ 0) :
    Translate Y z'' := by
  refine ⟨γ / α, fun w0 wt hf => ?_⟩
  have e := h w0 wt hf
  simp only [dotR_zero_left, mul_zero, Finset.sum_const_zero, zero_add] at e
  field_simp
  linarith

/-! ### Parallel integral vectors -/

lemma parallel_orth_eq_zero {b u : IntPt r} (hp : Parallel b u) (horth : dotI b u = 0)
    (hu : u ≠ 0) : b = 0 := by
  obtain ⟨k0, hk0⟩ : ∃ k0, u k0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hsq : 0 < ∑ i, u i * u i := by
    apply lt_of_lt_of_le (mul_self_pos.mpr hk0)
    exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ k0)
  have key : (∑ i, b i * u i) * u k0 = b k0 * ∑ i, u i * u i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have := hp i k0
    linear_combination u i * this
  have hdot : ∑ i, b i * u i = 0 := by simpa [dotI] using horth
  rw [hdot, zero_mul] at key
  have hbk0 : b k0 = 0 := by
    rcases mul_eq_zero.mp key.symm with h | h
    · exact h
    · linarith
  funext i
  have := hp i k0
  rw [hbk0, zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_right hk0

lemma ne_zero_of_not_parallel_left {b1 b2 : IntPt r} (h : ¬Parallel b1 b2) : b1 ≠ 0 := by
  rintro rfl
  exact h (fun i j => by simp)

lemma ne_zero_of_not_parallel_right {b1 b2 : IntPt r} (h : ¬Parallel b1 b2) : b2 ≠ 0 := by
  rintro rfl
  exact h (fun i j => by simp)

lemma dotI_combo (b1 b2 w : IntPt r) :
    dotI (dotI b2 w • b1 + (-dotI b1 w) • b2) w = 0 := by
  simp only [dotI, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

lemma combo_zero_imp {b1 b2 w : IntPt r} (h : ¬Parallel b1 b2)
    (hl : dotI b2 w • b1 + (-dotI b1 w) • b2 = 0) : dotI b1 w = 0 := by
  have hcoord : ∀ k, dotI b2 w * b1 k = dotI b1 w * b2 k := by
    intro k
    have := congrFun hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  obtain ⟨i, j, hij⟩ : ∃ i j, b1 i * b2 j ≠ b1 j * b2 i := by
    by_contra hc
    push Not at hc
    exact h hc
  have h2 : dotI b2 w = 0 := by
    have e : dotI b2 w * (b1 i * b2 j - b1 j * b2 i) = 0 := by
      linear_combination b2 j * hcoord i - b2 i * hcoord j
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd (sub_eq_zero.mp e) hij
  obtain ⟨k, hk⟩ : ∃ k, b2 k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ne_zero_of_not_parallel_right h (funext hc)
  have := hcoord k
  rw [h2, zero_mul] at this
  exact (mul_eq_zero.mp this.symm).resolve_right hk

/-! ### Rational vertices of the weight polytope -/

variable (Y) in
/-- Finitely many rational feasible weights whose convex hull contains every feasible weight. -/
structure SliceVerts (z'' : IntPt m) where
  s : ℕ
  hs : 0 < s
  lam : Fin s → ℚ
  cw : Fin s → IntPt (r + m) → ℚ
  feas : ∀ i, Feas Y z'' (lam i : ℝ) (fun x => (cw i x : ℝ))
  decomp : ∀ w0 wt, Feas Y z'' w0 wt → ∃ μ : Fin s → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
    w0 = ∑ i, μ i * (lam i : ℝ) ∧ ∀ x ∈ Y, wt x = ∑ i, μ i * (cw i x : ℝ)

theorem exists_sliceVerts (z'' : IntPt m) (hfe : Feasible Y z'') : Nonempty (SliceVerts Y z'') := by
  classical
  let A : Option (Fin m) → Option {x // x ∈ Y} → ℚ := fun k i =>
    Option.elim k 1 (fun j => Option.elim i 0 (fun x => (splitR x.1 j : ℚ)))
  let b : Option (Fin m) → ℚ := fun k => Option.elim k 1 (fun j => (z'' j : ℚ))
  let toω : ℝ → (IntPt (r + m) → ℝ) → Option {x // x ∈ Y} → ℝ := fun w0 wt i =>
    Option.elim i w0 (fun x => wt x.1)
  have hto : ∀ w0 wt, Feas Y z'' w0 wt → toω w0 wt ∈ polyR A b := by
    intro w0 wt hf
    refine ⟨fun i => ?_, fun k => ?_⟩
    · rcases i with _ | x
      · exact hf.1
      · exact hf.2.1 x.1 x.2
    · rcases k with _ | j
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_one, one_mul]
        rw [Finset.sum_coe_sort Y (fun x => wt x)]
        exact hf.2.2.1
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_zero, zero_mul, zero_add, Rat.cast_intCast]
        rw [Finset.sum_coe_sort Y (fun x => (splitR x j : ℝ) * wt x)]
        rw [← hf.2.2.2 j]
        apply Finset.sum_congr rfl
        intro x _
        ring
  have hof : ∀ ω ∈ polyR A b,
      Feas Y z'' (ω none) (fun x => if h : x ∈ Y then ω (some ⟨x, h⟩) else 0) := by
    intro ω hω
    have hrow : ∀ k, ∑ i, (A k i : ℝ) * ω i = b k := hω.2
    have hsumY : ∀ g : IntPt (r + m) → ℝ,
        ∑ x ∈ Y, (if h : x ∈ Y then ω (some ⟨x, h⟩) else 0) * g x =
          ∑ x : {x // x ∈ Y}, ω (some x) * g x.1 := by
      intro g
      rw [← Finset.sum_coe_sort Y]
      apply Finset.sum_congr rfl
      intro x _
      simp [x.2]
    refine ⟨hω.1 none, fun x hx => ?_, ?_, fun j => ?_⟩
    · simp only [hx, dite_true]
      exact hω.1 _
    · have h0 := hrow none
      rw [Fintype.sum_option] at h0
      simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
      have e := hsumY (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      exact h0
    · have hj := hrow (some j)
      rw [Fintype.sum_option] at hj
      simp only [A, b, Option.elim, Rat.cast_zero, zero_mul, zero_add, Rat.cast_intCast] at hj
      rw [hsumY (fun x => (splitR x j : ℝ)), ← hj]
      apply Finset.sum_congr rfl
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
  let ev : Fin s → Option {x // x ∈ Y} → ℚ := fun i => (E.equivFin.symm i).1
  have hev : ∀ i, ev i ∈ E := fun i => (E.equivFin.symm i).2
  let lam : Fin s → ℚ := fun i => ev i none
  let cw : Fin s → IntPt (r + m) → ℚ := fun i x => if h : x ∈ Y then ev i (some ⟨x, h⟩) else 0
  have hcw : ∀ i, (fun x => (cw i x : ℝ)) =
      (fun x => if h : x ∈ Y then castQ (ev i) (some ⟨x, h⟩) else 0) := by
    intro i
    funext x
    by_cases h : x ∈ Y <;> simp [cw, h, castQ]
  have hsumE : ∀ g : (Option {x // x ∈ Y} → ℝ) → ℝ,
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

end Slice

end AHSQ22
