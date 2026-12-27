module

public import Q22F_Flat
public import Q22F_Unimod

@[expose] public section


/-!
# Infinite observer sets contain arithmetic lines (Theorem 1.1, (i) ⇒ (ii))

The structural argument of Section 3 of the paper, from the minimal subspace to the
certificates of the line-closure theorem `step7_arithmetic_line_closure`.  The only
remaining hypothesis is Khinchin's flatness theorem in the form `KhinchinFlatness`.
-/

namespace AHSQ22

open scoped BigOperators

lemma int_bound_of_abs_le (z : ℤ) (K : ℝ) (h : |(z : ℝ)| ≤ K) : -⌈K⌉ ≤ z ∧ z ≤ ⌈K⌉ := by
  have h1 := abs_le.mp h
  have hK : K ≤ (⌈K⌉ : ℝ) := Int.le_ceil K
  constructor
  · have : (-(⌈K⌉ : ℝ)) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  · have : (z : ℝ) ≤ (⌈K⌉ : ℝ) := by linarith
    exact_mod_cast this

lemma finite_box (r : ℕ) (B : ℝ) : {yb : IntPt r | ∀ k, |(yb k : ℝ)| ≤ B}.Finite := by
  classical
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin r => Finset.Icc (-⌈B⌉) ⌈B⌉).finite_toSet ?_
  intro yb hyb
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  exact int_bound_of_abs_le _ _ (hyb k)

section Core

variable {r m : ℕ} {Y : Finset (IntPt (r + m))}

/-- Lemma 3.2 (common direction), without sequences: if every rank-one slice forces the
widths of the slices to concentrate near a line `ℝ (u_z, α_z)`, then some nonzero integral
`w` is orthogonal to all `u_z`. -/
theorem common_direction (hmin : HMin Y) (hΩ : (Omega Y).Infinite) {ι : Type*} (Z1 : Finset ι)
    (u : ι → IntPt r) (α C : ι → ℝ) (hC : ∀ z ∈ Z1, 0 ≤ C z)
    (hbound : ∀ z ∈ Z1, ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
      (∀ k, |(v k : ℝ) - t * u z k| ≤ C z) ∧ |(dotI v yb : ℝ) - t * α z| ≤ C z) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ z ∈ Z1, dotI (u z) w = 0 := by
  classical
  by_contra hno
  push Not at hno
  -- A rational left inverse of the matrix with rows `u z`.
  let A : Matrix Z1 (Fin r) ℚ := fun z k => (u z.1 k : ℚ)
  have hinj : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    by_contra hq0
    obtain ⟨D, w, hD, hw⟩ := exists_int_scale q
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hwne : w ≠ 0 := by
      intro hw0
      apply hq0
      funext k
      have := hw k
      rw [hw0] at this
      simp only [Pi.zero_apply, Int.cast_zero] at this
      simpa [hDq] using this.symm
    obtain ⟨z, hz, hzw⟩ := hno w hwne
    apply hzw
    have h0 : A.mulVec q ⟨z, hz⟩ = 0 := congrFun (LinearMap.mem_ker.mp hq) ⟨z, hz⟩
    have e : ((dotI (u z) w : ℤ) : ℚ) = D * A.mulVec q ⟨z, hz⟩ := by
      simp only [dotI, Matrix.mulVec, dotProduct, A, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hw k]
      ring
    rw [h0, mul_zero] at e
    exact_mod_cast e
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective hinj
  let L : Matrix (Fin r) Z1 ℚ := LinearMap.toMatrix' g
  have hLA : L * A = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
    have hAQ : LinearMap.toMatrix' A.mulVecLin = A := by
      ext i j
      simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hAQ] at h1
    exact h1
  have hrecon : ∀ yb : IntPt r, ∀ k,
      (yb k : ℝ) = ∑ z : Z1, (L k z : ℝ) * (dotI (u z.1) yb : ℝ) := by
    intro yb k
    have e := congrFun (congrArg
      (fun M : Matrix (Fin r) (Fin r) ℚ => M.mulVec (fun k => (yb k : ℚ))) hLA) k
    simp only [Matrix.one_mulVec] at e
    rw [← Matrix.mulVec_mulVec] at e
    have e' : (yb k : ℚ) = ∑ z : Z1, L k z * (dotI (u z.1) yb : ℚ) := by
      rw [← e]
      simp only [Matrix.mulVec, dotProduct, A, dotI, Int.cast_sum, Int.cast_mul]
    have e'' : ((yb k : ℚ) : ℝ) = ((∑ z : Z1, L k z * (dotI (u z.1) yb : ℚ) : ℚ) : ℝ) := by
      rw [e']
    push_cast at e''
    exact e''
  -- Norm bounds.
  let Sg : IntPt r → ℝ := fun yb => ∑ k, |(yb k : ℝ)|
  have hSg0 : ∀ yb, 0 ≤ Sg yb := fun yb => Finset.sum_nonneg (fun k _ => abs_nonneg _)
  let G : ℝ := ∑ k, ∑ z : Z1, |(L k z : ℝ)|
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun z _ => abs_nonneg _))
  have hSgle : ∀ yb, Sg yb ≤ G * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| := by
    intro yb
    set As := ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| with hAs
    have hk : ∀ k, |(yb k : ℝ)| ≤ (∑ z : Z1, |(L k z : ℝ)|) * As := by
      intro k
      rw [hrecon yb k]
      calc |∑ z : Z1, (L k z : ℝ) * (dotI (u z.1) yb : ℝ)|
          ≤ ∑ z : Z1, |(L k z : ℝ) * (dotI (u z.1) yb : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Z1, |(L k z : ℝ)| * |(dotI (u z.1) yb : ℝ)| := by simp [abs_mul]
        _ ≤ ∑ z : Z1, |(L k z : ℝ)| * As := by
          apply Finset.sum_le_sum
          intro z _
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun z : Z1 => |(dotI (u z.1) yb : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
        _ = (∑ z : Z1, |(L k z : ℝ)|) * As := (Finset.sum_mul _ _ _).symm
    calc Sg yb ≤ ∑ k, (∑ z : Z1, |(L k z : ℝ)|) * As := Finset.sum_le_sum (fun k _ => hk k)
      _ = G * As := (Finset.sum_mul _ _ _).symm
  -- Constants.
  let Cu : ℝ := ∑ z : Z1, C z.1
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun z _ => hC z.1 z.2)
  have hCle : ∀ z ∈ Z1, C z ≤ Cu := by
    intro z hz
    exact Finset.single_le_sum (f := fun z : Z1 => C z.1) (fun z _ => hC z.1 z.2)
      (Finset.mem_univ (⟨z, hz⟩ : Z1))
  let Au : ℝ := ∑ z : Z1, |α z.1|
  let n1 : ℝ := ((Finset.univ : Finset Z1).card : ℝ)
  have hn10 : 0 ≤ n1 := Nat.cast_nonneg _
  let P : ℝ := G * n1 * Cu
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg hG0 hn10) hCu0
  let T0 : ℝ := 2 * P + 1
  have hT0 : 0 < T0 := by positivity
  -- Exceptional sets.
  let E : ι → Set (IntPt r) := fun z =>
    {yb | yb ∈ Omega Y ∧ C z + C z * Sg yb < T0 * |(dotI (u z) yb : ℝ) - α z|}
  have hEfin : ∀ z ∈ Z1, (E z).Finite := by
    intro z hz
    apply finite_of_bounded_rel hmin (E z) (C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|))
    rintro yb ⟨hyb, hlt⟩
    obtain ⟨v, hv, t, hv1, hv2⟩ := hbound z hz yb hyb
    have hid : t * ((dotI (u z) yb : ℝ) - α z) =
        ((dotI v yb : ℝ) - t * α z) - ∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ) := by
      simp only [dotI, Int.cast_sum, Int.cast_mul, sub_mul, Finset.sum_sub_distrib]
      have e : ∑ x, t * ↑(u z x) * (↑(yb x) : ℝ) = t * ∑ x, (u z x : ℝ) * (yb x : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [e]
      ring
    have hsumle : |∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ)| ≤ C z * Sg yb := by
      calc |∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ)|
          ≤ ∑ k, |((v k : ℝ) - t * u z k) * (yb k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, |(v k : ℝ) - t * u z k| * |(yb k : ℝ)| := by simp [abs_mul]
        _ ≤ ∑ k, C z * |(yb k : ℝ)| :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hv1 k) (abs_nonneg _))
        _ = C z * Sg yb := (Finset.mul_sum _ _ _).symm
    have htT : |t| < T0 := by
      by_contra hge
      push Not at hge
      have h1 : T0 * |(dotI (u z) yb : ℝ) - α z| ≤ |t| * |(dotI (u z) yb : ℝ) - α z| :=
        mul_le_mul_of_nonneg_right hge (abs_nonneg _)
      have h2 : |t| * |(dotI (u z) yb : ℝ) - α z| ≤ C z + C z * Sg yb := by
        rw [← abs_mul, hid]
        exact (abs_sub _ _).trans (add_le_add hv2 hsumle)
      linarith
    have hUk : ∀ k, |(u z k : ℝ)| ≤ ∑ k, |(u z k : ℝ)| + |α z| := by
      intro k
      have := Finset.single_le_sum (f := fun k => |(u z k : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      linarith [abs_nonneg (α z)]
    have hαle : |α z| ≤ ∑ k, |(u z k : ℝ)| + |α z| := by
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg ((u z k : ℝ)))]
    refine ⟨hyb, v, hv, fun k => ?_, ?_⟩
    · calc |(v k : ℝ)| = |((v k : ℝ) - t * u z k) + t * u z k| := by ring_nf
        _ ≤ |(v k : ℝ) - t * u z k| + |t * u z k| := abs_add_le _ _
        _ ≤ C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|) := by
          rw [abs_mul]
          have := mul_le_mul htT.le (hUk k) (abs_nonneg _) hT0.le
          linarith [hv1 k]
    · calc |(dotI v yb : ℝ)| = |((dotI v yb : ℝ) - t * α z) + t * α z| := by ring_nf
        _ ≤ |(dotI v yb : ℝ) - t * α z| + |t * α z| := abs_add_le _ _
        _ ≤ C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|) := by
          rw [abs_mul]
          have := mul_le_mul htT.le hαle (abs_nonneg _) hT0.le
          linarith
  have hfinE : (⋃ z ∈ (Z1 : Set ι), E z).Finite :=
    Set.Finite.biUnion Z1.finite_toSet (fun z hz => hEfin z hz)
  let Bnd : ℝ := G * T0 * Au + P
  have hbig : Omega Y ⊆ (⋃ z ∈ (Z1 : Set ι), E z) ∪ {yb | ∀ k, |(yb k : ℝ)| ≤ Bnd} := by
    intro yb hyb
    by_cases hin : yb ∈ ⋃ z ∈ (Z1 : Set ι), E z
    · exact Or.inl hin
    · right
      have hle : ∀ z ∈ Z1, T0 * |(dotI (u z) yb : ℝ) - α z| ≤ C z + C z * Sg yb := by
        intro z hz
        by_contra hlt
        push Not at hlt
        exact hin (Set.mem_biUnion (Finset.mem_coe.mpr hz) ⟨hyb, hlt⟩)
      have hz' : ∀ z : Z1, T0 * |(dotI (u z.1) yb : ℝ)| ≤ T0 * |α z.1| + (Cu + Cu * Sg yb) := by
        intro z
        have h1 := hle z.1 z.2
        have h2 : |(dotI (u z.1) yb : ℝ)| ≤ |(dotI (u z.1) yb : ℝ) - α z.1| + |α z.1| := by
          calc |(dotI (u z.1) yb : ℝ)| = |((dotI (u z.1) yb : ℝ) - α z.1) + α z.1| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h3 := hCle z.1 z.2
        have h4 : C z.1 * Sg yb ≤ Cu * Sg yb := mul_le_mul_of_nonneg_right h3 (hSg0 yb)
        have h5 := mul_le_mul_of_nonneg_left h2 hT0.le
        linarith
      have hsumA : T0 * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| ≤
          T0 * Au + n1 * (Cu + Cu * Sg yb) := by
        rw [Finset.mul_sum]
        calc ∑ z : Z1, T0 * |(dotI (u z.1) yb : ℝ)|
            ≤ ∑ z : Z1, (T0 * |α z.1| + (Cu + Cu * Sg yb)) := Finset.sum_le_sum (fun z _ => hz' z)
          _ = T0 * Au + n1 * (Cu + Cu * Sg yb) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h1 : T0 * Sg yb ≤ G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) := by
        calc T0 * Sg yb ≤ T0 * (G * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)|) :=
              mul_le_mul_of_nonneg_left (hSgle yb) hT0.le
          _ = G * (T0 * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)|) := by ring
          _ ≤ G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) := mul_le_mul_of_nonneg_left hsumA hG0
      have e1 : G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) = G * T0 * Au + P + P * Sg yb := by
        simp only [P]
        ring
      have e2 : T0 * Sg yb = 2 * (P * Sg yb) + Sg yb := by
        simp only [T0]
        ring
      have hPS : 0 ≤ P * Sg yb := mul_nonneg hP0 (hSg0 yb)
      have hSgB : Sg yb ≤ Bnd := by
        simp only [Bnd]
        linarith
      intro k
      have hk : |(yb k : ℝ)| ≤ Sg yb :=
        Finset.single_le_sum (f := fun k => |(yb k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
      linarith
  exact hΩ ((hfinE.union (finite_box r Bnd)).subset hbig)

/-! ### Per-slice facts, stated without the vertex data -/

lemma slice_intRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) {z'' : IntPt m} (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') :
    ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b :=
  (exists_sliceVerts z'' hfe).elim fun V => V.exists_intRel hr hF hmin hΩ hnt

lemma slice_rank1_bound (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) {z'' : IntPt m}
    (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') (h1 : Rank1 Y z'') {u : IntPt r}
    (hu : u ≠ 0) {αu γu : ℝ} (hrelu : IsRelR Y z'' (coePt u) αu γu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
      (∀ k, |(v k : ℝ) - t * u k| ≤ C) ∧ |(dotI v yb : ℝ) - t * αu| ≤ C := by
  obtain ⟨V⟩ := exists_sliceVerts z'' hfe
  obtain ⟨C, hC, hfl⟩ := V.flat hr hF
  refine ⟨C, hC, fun yb hyb => ?_⟩
  obtain ⟨v, hv, u', α', hV, h1', h2'⟩ := hfl yb hyb
  obtain ⟨t, ht1, ht2⟩ := V.rank1_line hnt h1 hu hrelu (V.isRelR_of_VRel hV)
  refine ⟨v, hv, t, fun k => ?_, ?_⟩
  · have := h1' k
    rwa [ht1 k] at this
  · rwa [ht2] at h2'

lemma slice_rat {z'' : IntPt m} (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') {b : IntPt r}
    {α γ : ℝ} (h : IsRelR Y z'' (coePt b) α γ) : ∃ αq γq : ℚ, α = αq ∧ γ = γq :=
  (exists_sliceVerts z'' hfe).elim fun V => V.rat_of_isRelR hnt h

lemma slice_rat_translate {z'' : IntPt m} (hfe : Feasible Y z'') (ht : Translate Y z'') :
    ∃ l0 : ℚ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = (l0 : ℝ) :=
  (exists_sliceVerts z'' hfe).elim fun V => V.rat_of_translate ht

lemma feas_mem_box {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (r + m) → ℝ} (hf : Feas Y z'' w0 wt) :
    z'' ∈ Fintype.piFinset (fun _ : Fin m =>
      Finset.Icc (-(∑ x ∈ Y, ∑ j, |splitR x j|)) (∑ x ∈ Y, ∑ j, |splitR x j|)) := by
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  set Bd : ℤ := ∑ x ∈ Y, ∑ j, |splitR x j| with hBd
  have hreal : |(z'' j : ℝ)| ≤ (Bd : ℝ) := by
    rw [← hf.2.2.2 j]
    calc |∑ x ∈ Y, wt x * (splitR x j : ℝ)| ≤ ∑ x ∈ Y, |wt x * (splitR x j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Y, ∑ j', |(splitR x j' : ℝ)| := by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul, abs_of_nonneg (hf.2.1 x hx)]
        calc wt x * |(splitR x j : ℝ)| ≤ 1 * |(splitR x j : ℝ)| :=
              mul_le_mul_of_nonneg_right (hf.wt_le_one x hx) (abs_nonneg _)
          _ = |(splitR x j : ℝ)| := one_mul _
          _ ≤ ∑ j', |(splitR x j' : ℝ)| :=
            Finset.single_le_sum (f := fun j' => |(splitR x j' : ℝ)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
      _ = (Bd : ℝ) := by simp [hBd]
  have h1 := abs_le.mp hreal
  constructor
  · have : (-(Bd : ℝ)) ≤ (z'' j : ℝ) := h1.1
    exact_mod_cast this
  · exact_mod_cast h1.2

/-- The structural core: in the normal form `ℤ^r × {0}` with the minimality property,
an infinite observer set contains an arithmetic line. -/
theorem core_arith (hF : ∀ r, 0 < r → ∃ F, KhinchinFlatness r F) (r m : ℕ)
    (Y : Finset (IntPt (r + m))) (hr : 0 < r) (hΩ : (Omega Y).Infinite) (hmin : HMin Y) :
    HasArithLine (ObsSet Y) := by
  classical
  obtain ⟨F, hF'⟩ := hF r hr
  let Bd : ℤ := ∑ x ∈ Y, ∑ j, |splitR x j|
  let Zb : Finset (IntPt m) := Fintype.piFinset fun _ => Finset.Icc (-Bd) Bd
  have hcover : ∀ z'' w0 wt, Feas Y z'' w0 wt → z'' ∈ Zb := fun z'' w0 wt hf => feas_mem_box hf
  -- Rank-one slices and the common direction `w` (Lemma 3.2).
  let Z1 := Zb.filter (fun z => Feasible Y z ∧ ¬Translate Y z ∧ Rank1 Y z)
  have hdata : ∀ z ∈ Z1, ∃ u : IntPt r, u ≠ 0 ∧ ∃ αu γu : ℝ, IsRelR Y z (coePt u) αu γu ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
        (∀ k, |(v k : ℝ) - t * u k| ≤ C) ∧ |(dotI v yb : ℝ) - t * αu| ≤ C := by
    intro z hz
    obtain ⟨_, hfe, hnt, h1⟩ := Finset.mem_filter.mp hz
    obtain ⟨u, hu, α, γ, hrel⟩ := slice_intRel hr hF' hmin hΩ hfe hnt
    obtain ⟨C, hC, hb⟩ := slice_rank1_bound hr hF' hfe hnt h1 hu hrel
    exact ⟨u, hu, α, γ, hrel, C, hC, hb⟩
  choose! uZ huZ αZ γZ hrelZ CZ hCZ hbZ using hdata
  obtain ⟨w, hw, hwZ⟩ := common_direction hmin hΩ Z1 uZ αZ CZ hCZ hbZ
  -- Every non-translate slice has a nonzero integral relation direction orthogonal to `w`.
  have hperp : ∀ z ∈ Zb, Feasible Y z → ¬Translate Y z → ∃ b : IntPt r, b ≠ 0 ∧
      dotI b w = 0 ∧ ∃ α γ : ℝ, IsRelR Y z (coePt b) α γ := by
    intro z hz hfe hnt
    by_cases h1 : Rank1 Y z
    · have hz1 : z ∈ Z1 := Finset.mem_filter.mpr ⟨hz, hfe, hnt, h1⟩
      exact ⟨uZ z, huZ z hz1, hwZ z hz1, αZ z, γZ z, hrelZ z hz1⟩
    · simp only [Rank1, not_forall] at h1
      obtain ⟨b1, b2, hb1, hb2, hnp⟩ := h1
      by_cases hl : dotI b2 w • b1 + (-dotI b1 w) • b2 = 0
      · obtain ⟨α, γ, hr1⟩ := hb1
        exact ⟨b1, ne_zero_of_not_parallel_left hnp, combo_zero_imp hnp hl, α, γ, hr1⟩
      · obtain ⟨α, γ, hrl⟩ := intRel_lin hb1 hb2 (dotI b2 w) (-dotI b1 w)
        exact ⟨_, hl, dotI_combo b1 b2 w, α, γ, hrl⟩
  choose! bZ hbZne hbZw αB γB hrelB using hperp
  have hrat : ∀ z ∈ Zb, Feasible Y z → ¬Translate Y z →
      ∃ αq γq : ℚ, αB z = αq ∧ γB z = γq :=
    fun z hz hfe hnt => slice_rat hfe hnt (hrelB z hz hfe hnt)
  choose! αQ γQ hαQ hγQ using hrat
  -- The base observer `p̄₀` avoids finitely many hyperplanes.
  let NT := Zb.filter (fun z => Feasible Y z ∧ ¬Translate Y z)
  let Hset : Set (IntPt r) := ⋃ z ∈ (NT : Set (IntPt m)),
    {yb | yb ∈ Omega Y ∧ dotI (((αQ z).den : ℤ) • bZ z) yb = (αQ z).num}
  have hHfin : Hset.Finite := by
    refine Set.Finite.biUnion NT.finite_toSet (fun z hz => ?_)
    have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    apply hmin
    intro h0
    apply hbZne z hz'.1 hz'.2.1 hz'.2.2
    funext k
    have := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (αQ z).den_nz)
  obtain ⟨p0, hp0Ω, hp0H⟩ := (hΩ.sdiff hHfin).nonempty
  -- Certificates for all slices.
  have hcert : ∀ z'' : IntPt m, Nonempty (SliceLineCert Y p0 w z'') := by
    intro z''
    by_cases hfe : Feasible Y z''
    · have hz : z'' ∈ Zb := by
        obtain ⟨w0, wt, hf⟩ := hfe
        exact hcover _ _ _ hf
      by_cases ht : Translate Y z''
      · obtain ⟨l0, hl0⟩ := slice_rat_translate hfe ht
        exact ⟨mkPureTranslateCert Y p0 w z'' l0
          (fun w0 wt h1 h2 h3 h4 => hl0 w0 wt ⟨h1, h2, h3, h4⟩)⟩
      · have hb := hbZne z'' hz hfe ht
        have hbw := hbZw z'' hz hfe ht
        have hrel := hrelB z'' hz hfe ht
        have hα := hαQ z'' hz hfe ht
        have hγ := hγQ z'' hz hfe ht
        set b := bZ z''
        set αq := αQ z''
        set γq := γQ z''
        obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hb (funext hc)
        let a : RatPt r := fun i => if i = j then αq / (b j : ℚ) else 0
        have hba : ∑ i, (b i : ℝ) * (a i : ℝ) = (αq : ℝ) := by
          rw [Finset.sum_eq_single j]
          · have hbj : (b j : ℝ) ≠ 0 := by exact_mod_cast hj
            simp only [a, ite_true]
            push_cast
            field_simp
          · intro i _ hi
            simp [a, hi]
          · intro h
            exact absurd (Finset.mem_univ j) h
        have hDpos : 0 < αq.den * γq.den := Nat.mul_pos αq.den_pos γq.den_pos
        have hαnum : (αq : ℝ) * αq.den = αq.num := by exact_mod_cast Rat.mul_den_eq_num αq
        have hγnum : (γq : ℝ) * γq.den = γq.num := by exact_mod_cast Rat.mul_den_eq_num γq
        refine ⟨mkPerpSliceCert Y p0 w z'' b a γq (αq.den * γq.den) hDpos hbw ?_ ?_ ?_ ?_⟩
        · intro w0 wt h1 h2 h3 h4
          have e := hrel w0 wt ⟨h1, h2, h3, h4⟩
          simp only [dotR_coePt] at e
          rw [hba, ← hα, e, hγ]
        · refine ⟨(αq.den : ℤ) * γq.num, ?_⟩
          push_cast
          rw [← hγnum]
          ring
        · refine ⟨(γq.den : ℤ) * ((αq.den : ℤ) * dotI b p0 - αq.num), ?_, ?_⟩
          · intro h0
            rcases mul_eq_zero.mp h0 with h | h
            · exact γq.den_nz (by exact_mod_cast h)
            · apply hp0H
              refine Set.mem_biUnion (x := z'') ?_ ⟨hp0Ω, ?_⟩
              · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, hfe, ht⟩)
              · have hdot : dotI (((αQ z'').den : ℤ) • bZ z'') p0 =
                    ((αQ z'').den : ℤ) * dotI (bZ z'') p0 := by
                  simp [dotI, Finset.mul_sum, mul_assoc]
                rw [hdot]
                linarith
          · have hsum : ∑ i, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = (dotI b p0 : ℝ) - αq := by
              rw [← hba]
              simp only [dotI, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
            rw [hsum]
            push_cast
            rw [← hαnum]
            ring
        · intro hz0
          have e := hrel 1 (fun _ => 0) (by rw [hz0]; exact feas_zero_one)
          simp only [zero_mul, Finset.sum_const_zero, one_mul, zero_add] at e
          rw [hba, ← hα, ← hγ, e]
    · exact ⟨mkPureTranslateCert Y p0 w z'' 0
        (fun w0 wt h1 h2 h3 h4 => absurd ⟨w0, wt, h1, h2, h3, h4⟩ hfe)⟩
  exact step7_arithmetic_line_closure Y p0 w hw hp0Ω Zb
    (fun z'' w0 wt h1 h2 h3 h4 => hcover z'' w0 wt ⟨h1, h2, h3, h4⟩)
    (fun z'' _ => Classical.choice (hcert z''))

end Core

/-- **Theorem 1.1, (i) ⇒ (ii)**, assuming only Khinchin's flatness theorem: if a finite set
`X ⊆ ℤ^d` has infinitely many observers, then `Obs(X)` contains an arithmetic line. -/
theorem arith_line_of_flatness (hF : ∀ r, 0 < r → ∃ F, KhinchinFlatness r F) {d : ℕ}
    (X : Finset (IntPt d)) (hinf : (ObsSet X).Infinite) : HasArithLine (ObsSet X) :=
  hasArithLine_of_core (fun r m Y hr hΩ hmin => core_arith hF r m Y hr hΩ hmin) X hinf

end AHSQ22
