module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section


namespace AHSQ22

open scoped BigOperators

/-- Integer lattice points in Z^d. -/
abbrev IntPt (d : ℕ) := Fin d → ℤ

/-- Real points in R^d. -/
abbrev RealPt (d : ℕ) := Fin d → ℝ

/-- Rational points in Q^d. -/
abbrev RatPt (d : ℕ) := Fin d → ℚ

/-- Canonical embedding Z^d -> R^d. -/
def coePt {d : ℕ} (x : IntPt d) : RealPt d := fun i => (x i : ℝ)

/-- Canonical embedding Q^d -> R^d. -/
def coeRatPt {d : ℕ} (x : RatPt d) : RealPt d := fun i => (x i : ℝ)

/-- Dot product in R^d. -/
def dotR {d : ℕ} (u v : RealPt d) : ℝ := ∑ i : Fin d, u i * v i

/-- Dot product of an integer vector and a real vector. -/
def dotIR {d : ℕ} (u : IntPt d) (v : RealPt d) : ℝ := ∑ i : Fin d, (u i : ℝ) * v i

/-- Dot product in Z^d. -/
def dotI {d : ℕ} (u v : IntPt d) : ℤ := ∑ i : Fin d, u i * v i

/-- Dot product in Q^d. -/
def dotQ {d : ℕ} (u v : RatPt d) : ℚ := ∑ i : Fin d, u i * v i

/-- Pointwise addition on Z^d. -/
def addI {d : ℕ} (x y : IntPt d) : IntPt d := fun i => x i + y i

/-- Pointwise scalar multiplication on Z^d. -/
def smulI {d : ℕ} (k : ℤ) (v : IntPt d) : IntPt d := fun i => k * v i

/-- Pointwise linear combination p0 + k * v in Z^d. -/
def linePt {d : ℕ} (p0 v : IntPt d) (k : ℤ) : IntPt d := fun i => p0 i + k * v i

lemma coePt_injective {d : ℕ} : Function.Injective (@coePt d) := by
  intro x y h
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast hi

lemma dotIR_coePt {d : ℕ} (u x : IntPt d) : dotIR u (coePt x) = (dotI u x : ℝ) := by
  unfold dotIR dotI coePt
  push_cast
  rfl

/-- Membership in the convex hull of a finite set S subset R^d. -/
def InConvHull {d : ℕ} (S : Finset (RealPt d)) (z : RealPt d) : Prop :=
  ∃ w : RealPt d → ℝ,
    (∀ x ∈ S, 0 ≤ w x) ∧
    (∑ x ∈ S, w x = 1) ∧
    (∀ i : Fin d, ∑ x ∈ S, w x * x i = z i)

/-- A finite set X subset Z^d is lattice-convex if conv(X) cap Z^d = X. -/
def IsLatticeConvex {d : ℕ} (X : Finset (IntPt d)) : Prop :=
  ∀ z : IntPt d, InConvHull (X.image coePt) (coePt z) → z ∈ X

/-- A point y in Z^d \ X observes X if conv(X union {y}) cap Z^d = X union {y}. -/
def IsObserver {d : ℕ} (X : Finset (IntPt d)) (y : IntPt d) : Prop :=
  y ∉ X ∧ ∀ z : IntPt d, InConvHull ((insert y X).image coePt) (coePt z) → z ∈ insert y X

/-- The set Obs(X) of all observers of X. -/
def ObsSet {d : ℕ} (X : Finset (IntPt d)) : Set (IntPt d) :=
  { y | IsObserver X y }

/-- S contains a bi-infinite arithmetic line p0 + Z * v with v != 0. -/
def HasArithLine {d : ℕ} (S : Set (IntPt d)) : Prop :=
  ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℤ, linePt p0 v k ∈ S

/-- S contains an arithmetic ray p0 + Z_{>= 0} * v with v != 0. -/
def HasArithRay {d : ℕ} (S : Set (IntPt d)) : Prop :=
  ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, linePt p0 v (k : ℤ) ∈ S

theorem hasArithLine_imp_hasArithRay {d : ℕ} {S : Set (IntPt d)}
    (h : HasArithLine S) : HasArithRay S := by
  rcases h with ⟨p0, v, hv, hline⟩
  exact ⟨p0, v, hv, fun k => hline (k : ℤ)⟩

theorem hasArithRay_imp_infinite {d : ℕ} {S : Set (IntPt d)}
    (h : HasArithRay S) : S.Infinite := by
  rcases h with ⟨p0, v, hv, hray⟩
  have hcoord : ∃ i : Fin d, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    funext i
    exact hall i
  rcases hcoord with ⟨i0, hi0⟩
  have hinj : Function.Injective (fun k : ℕ => linePt p0 v (k : ℤ)) := by
    intro k1 k2 heq
    have h1 : p0 i0 + (k1 : ℤ) * v i0 = p0 i0 + (k2 : ℤ) * v i0 := congrFun heq i0
    have h2 : ((k1 : ℤ) - (k2 : ℤ)) * v i0 = 0 := by linarith
    have h3 : (k1 : ℤ) - (k2 : ℤ) = 0 := (mul_eq_zero.mp h2).resolve_right hi0
    omega
  exact Set.infinite_of_injective_forall_mem hinj hray

/-- Explicit characterization of conv(X union {y}) using weights (w0, w_x). -/
theorem inConvHull_insert_iff {d : ℕ} (X : Finset (IntPt d)) (y : IntPt d) (hy : y ∉ X)
    (z : RealPt d) :
    InConvHull ((insert y X).image coePt) z ↔
      ∃ (w0 : ℝ) (w : IntPt d → ℝ),
        0 ≤ w0 ∧
        (∀ x ∈ X, 0 ≤ w x) ∧
        w0 + ∑ x ∈ X, w x = 1 ∧
        (∀ i : Fin d, w0 * (y i : ℝ) + ∑ x ∈ X, w x * (x i : ℝ) = z i) := by
  have hy_img : coePt y ∉ X.image coePt := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxy⟩
    exact hy (coePt_injective hxy ▸ hx)
  rw [Finset.image_insert]
  constructor
  · rintro ⟨W, hW_nonneg, hW_sum, hW_coord⟩
    refine ⟨W (coePt y), fun x => W (coePt x), ?_, ?_, ?_, ?_⟩
    · exact hW_nonneg _ (Finset.mem_insert_self _ _)
    · intro x hx
      exact hW_nonneg _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem coePt hx))
    · rw [Finset.sum_insert hy_img] at hW_sum
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hW_sum
      exact hW_sum
    · intro i
      have hi := hW_coord i
      rw [Finset.sum_insert hy_img] at hi
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hi
      exact hi
  · rintro ⟨w0, w, hw0, hw, hsum, hcoord⟩
    classical
    let W : RealPt d → ℝ := fun p =>
      if p = coePt y then w0
      else if h : ∃ x ∈ X, coePt x = p then w (Classical.choose h) else 0
    have hWy : W (coePt y) = w0 := by simp [W]
    have hWx : ∀ x ∈ X, W (coePt x) = w x := by
      intro x hx
      have hne : coePt x ≠ coePt y := fun h => hy (coePt_injective h ▸ hx)
      have hex : ∃ a ∈ X, coePt a = coePt x := ⟨x, hx, rfl⟩
      have hchoose : Classical.choose hex = x := coePt_injective (Classical.choose_spec hex).2
      simp [W, hne, hex, hchoose]
    refine ⟨W, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpX
      · rw [hWy]; exact hw0
      · rcases Finset.mem_image.mp hpX with ⟨x, hx, rfl⟩
        rw [hWx x hx]; exact hw x hx
    · rw [Finset.sum_insert hy_img, hWy,
          Finset.sum_image (fun a _ b _ h => coePt_injective h)]
      rw [Finset.sum_congr rfl (fun x hx => hWx x hx)]
      exact hsum
    · intro i
      rw [Finset.sum_insert hy_img, hWy,
          Finset.sum_image (fun a _ b _ h => coePt_injective h)]
      have hcongr : ∑ x ∈ X, W (coePt x) * coePt x i = ∑ x ∈ X, w x * (x i : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hWx x hx]; rfl
      rw [hcongr]
      exact hcoord i

/-- Unimodular affine transformation on Z^d: x |-> U * x + b with U in GL_d(Z). -/
structure UnimodularAffine (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℤ
  inv : Matrix (Fin d) (Fin d) ℤ
  shift : IntPt d
  mul_inv : mat * inv = 1
  inv_mul : inv * mat = 1

namespace UnimodularAffine

def applyI {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) : IntPt d :=
  fun i => (∑ j : Fin d, T.mat i j * x j) + T.shift i

def symmI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) : IntPt d :=
  fun i => ∑ j : Fin d, T.inv i j * (y j - T.shift j)

def applyR {d : ℕ} (T : UnimodularAffine d) (x : RealPt d) : RealPt d :=
  fun i => (∑ j : Fin d, (T.mat i j : ℝ) * x j) + (T.shift i : ℝ)

lemma symmI_applyI {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) :
    T.symmI (T.applyI x) = x := by
  funext i
  unfold symmI applyI
  simp only [add_sub_cancel_right]
  calc
    ∑ j : Fin d, T.inv i j * ∑ k : Fin d, T.mat j k * x k
      = ∑ j : Fin d, ∑ k : Fin d, (T.inv i j * T.mat j k) * x k := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ k : Fin d, (∑ j : Fin d, T.inv i j * T.mat j k) * x k := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
    _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * x k := by
          apply Finset.sum_congr rfl; intro k _
          have h := congrFun (congrFun T.inv_mul i) k
          simp only [Matrix.mul_apply] at h
          rw [h]
    _ = x i := by simp [Matrix.one_apply]

lemma applyI_symmI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) :
    T.applyI (T.symmI y) = y := by
  funext i
  unfold applyI symmI
  have hsum : ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * (y k - T.shift k)
      = y i - T.shift i := by
    calc
      ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * (y k - T.shift k)
        = ∑ j : Fin d, ∑ k : Fin d, (T.mat i j * T.inv j k) * (y k - T.shift k) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k : Fin d, (∑ j : Fin d, T.mat i j * T.inv j k) * (y k - T.shift k) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
      _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * (y k - T.shift k) := by
            apply Finset.sum_congr rfl; intro k _
            have h := congrFun (congrFun T.mul_inv i) k
            simp only [Matrix.mul_apply] at h
            rw [h]
      _ = y i - T.shift i := by simp [Matrix.one_apply]
  linarith

lemma applyI_injective {d : ℕ} (T : UnimodularAffine d) : Function.Injective T.applyI :=
  Function.LeftInverse.injective T.symmI_applyI

lemma applyR_coePt {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) :
    T.applyR (coePt x) = coePt (T.applyI x) := by
  funext i
  unfold applyR applyI coePt
  push_cast
  rfl

/-- Inverse unimodular affine transformation. -/
def inverse {d : ℕ} (T : UnimodularAffine d) : UnimodularAffine d where
  mat := T.inv
  inv := T.mat
  shift := fun i => -(∑ j : Fin d, T.inv i j * T.shift j)
  mul_inv := T.inv_mul
  inv_mul := T.mul_inv

lemma inverse_applyI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) :
    T.inverse.applyI y = T.symmI y := by
  funext i
  unfold inverse applyI symmI
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma inConvHull_map_applyR {d : ℕ} (T : UnimodularAffine d) (S : Finset (IntPt d))
    (z : IntPt d) (h : InConvHull (S.image coePt) (coePt z)) :
    InConvHull ((S.image T.applyI).image coePt) (coePt (T.applyI z)) := by
  classical
  rcases h with ⟨w, hw_nonneg, hw_sum, hw_coord⟩
  let W : RealPt d → ℝ := fun p =>
    if h : ∃ x ∈ S, coePt (T.applyI x) = p then w (coePt (Classical.choose h)) else 0
  have hW_val : ∀ x ∈ S, W (coePt (T.applyI x)) = w (coePt x) := by
    intro x hx
    have hex : ∃ a ∈ S, coePt (T.applyI a) = coePt (T.applyI x) := ⟨x, hx, rfl⟩
    have hch : Classical.choose hex = x :=
      T.applyI_injective (coePt_injective (Classical.choose_spec hex).2)
    simp [W, hex, hch]
  have himg_eq : (S.image T.applyI).image coePt = S.image (fun x => coePt (T.applyI x)) := by
    ext p; simp
  have hinj_c : Function.Injective (fun x : IntPt d => coePt (T.applyI x)) :=
    coePt_injective.comp T.applyI_injective
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    rw [himg_eq] at hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [hW_val x hx]
    exact hw_nonneg _ (Finset.mem_image_of_mem coePt hx)
  · rw [himg_eq, Finset.sum_image (fun a _ b _ h => hinj_c h)]
    rw [Finset.sum_congr rfl (fun x hx => hW_val x hx)]
    rw [← Finset.sum_image (fun a _ b _ h => coePt_injective h)]
    exact hw_sum
  · intro i
    rw [himg_eq, Finset.sum_image (fun a _ b _ h => hinj_c h)]
    have hsum_eq : ∑ x ∈ S, W (coePt (T.applyI x)) * (coePt (T.applyI x)) i =
        ∑ x ∈ S, w (coePt x) * ((∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)) + (T.shift i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hW_val x hx, ← T.applyR_coePt x]
      rfl
    rw [hsum_eq]
    have h1 : ∑ x ∈ S, w (coePt x) * ((∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)) + (T.shift i : ℝ))
        = (∑ j : Fin d, (T.mat i j : ℝ) * ∑ x ∈ S, w (coePt x) * (x j : ℝ)) +
          (∑ x ∈ S, w (coePt x)) * (T.shift i : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      calc
        ∑ x ∈ S, w (coePt x) * ∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)
          = ∑ x ∈ S, ∑ j : Fin d, (T.mat i j : ℝ) * (w (coePt x) * (x j : ℝ)) := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j : Fin d, ∑ x ∈ S, (T.mat i j : ℝ) * (w (coePt x) * (x j : ℝ)) := Finset.sum_comm
        _ = ∑ j : Fin d, (T.mat i j : ℝ) * ∑ x ∈ S, w (coePt x) * (x j : ℝ) := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]
    rw [h1]
    have hw_sum' : ∑ x ∈ S, w (coePt x) = 1 := by
      rw [← Finset.sum_image (fun a _ b _ h => coePt_injective h)]; exact hw_sum
    have hw_coord' : ∀ j : Fin d, ∑ x ∈ S, w (coePt x) * (x j : ℝ) = (z j : ℝ) := by
      intro j
      have hj := hw_coord j
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hj
      exact hj
    rw [hw_sum', one_mul]
    simp only [hw_coord']
    rw [← T.applyR_coePt z]
    rfl

theorem isObserver_iff_map {d : ℕ} (T : UnimodularAffine d) (X : Finset (IntPt d))
    (y : IntPt d) :
    IsObserver X y ↔ IsObserver (X.image T.applyI) (T.applyI y) := by
  classical
  constructor
  · rintro ⟨hy, hobs⟩
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxy⟩
      exact hy (T.applyI_injective hxy ▸ hx)
    · intro z hz
      have hpre := T.inverse.inConvHull_map_applyR (insert (T.applyI y) (X.image T.applyI)) z hz
      have hset : (insert (T.applyI y) (X.image T.applyI)).image T.inverse.applyI = insert y X := by
        ext a
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨b, rfl | ⟨x, hx, rfl⟩, rfl⟩
          · left; rw [T.inverse_applyI, T.symmI_applyI]
          · right; rw [T.inverse_applyI, T.symmI_applyI]; exact hx
        · rintro (ha_eq | ha)
          · subst ha_eq
            exact ⟨T.applyI a, Or.inl rfl, by rw [T.inverse_applyI, T.symmI_applyI]⟩
          · exact ⟨T.applyI a, Or.inr ⟨a, ha, rfl⟩, by rw [T.inverse_applyI, T.symmI_applyI]⟩
      rw [hset] at hpre
      have hmem := hobs (T.inverse.applyI z) hpre
      have hz_eq : T.applyI (T.inverse.applyI z) = z := by
        rw [T.inverse_applyI, T.applyI_symmI]
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · rw [← hz_eq, h1]; exact Finset.mem_insert_self _ _
      · rw [← hz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem T.applyI h2)
  · rintro ⟨hy, hobs⟩
    refine ⟨?_, ?_⟩
    · intro hmem
      exact hy (Finset.mem_image_of_mem T.applyI hmem)
    · intro z hz
      have hmap := T.inConvHull_map_applyR (insert y X) z hz
      have hset : (insert y X).image T.applyI = insert (T.applyI y) (X.image T.applyI) := by
        rw [Finset.image_insert]
      rw [hset] at hmap
      have hmem := hobs (T.applyI z) hmap
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (T.applyI_injective h1))
      · rcases Finset.mem_image.mp h2 with ⟨x, hx, hxz⟩
        exact Finset.mem_insert_of_mem (T.applyI_injective hxz ▸ hx)

lemma applyI_linePt {d : ℕ} (T : UnimodularAffine d) (p0 v : IntPt d) (k : ℤ) :
    T.applyI (linePt p0 v k) = linePt (T.applyI p0) (fun i => ∑ j : Fin d, T.mat i j * v j) k := by
  funext i
  unfold applyI linePt
  simp only [mul_add, Finset.sum_add_distrib]
  have hmul : ∑ j : Fin d, T.mat i j * (k * v j) = k * ∑ j : Fin d, T.mat i j * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hmul]
  ring

theorem hasArithLine_iff_map {d : ℕ} (T : UnimodularAffine d) (X : Finset (IntPt d)) :
    HasArithLine (ObsSet X) ↔ HasArithLine (ObsSet (X.image T.applyI)) := by
  constructor
  · rintro ⟨p0, v, hv, hline⟩
    let v' : IntPt d := fun i => ∑ j : Fin d, T.mat i j * v j
    have hv' : v' ≠ 0 := by
      intro hzero
      apply hv
      have h1 := congrArg (fun u => T.symmI (fun i => u i + T.shift i)) hzero
      -- directly use T.inv * T.mat = 1
      funext i
      have hi : ∑ j : Fin d, T.inv i j * v' j = 0 := by
        simp [hzero]
      have hcalc : ∑ j : Fin d, T.inv i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.inv i j * ∑ k : Fin d, T.mat j k * v k
            = ∑ j : Fin d, ∑ k : Fin d, (T.inv i j * T.mat j k) * v k := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ k : Fin d, (∑ j : Fin d, T.inv i j * T.mat j k) * v k := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [Finset.sum_mul]
          _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * v k := by
                apply Finset.sum_congr rfl; intro k _
                have h := congrFun (congrFun T.inv_mul i) k
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      rw [hcalc] at hi
      exact hi
    refine ⟨T.applyI p0, v', hv', fun k => ?_⟩
    rw [← T.applyI_linePt p0 v k]
    exact (T.isObserver_iff_map X _).mp (hline k)
  · rintro ⟨p0, v, hv, hline⟩
    let v' : IntPt d := fun i => ∑ j : Fin d, T.inv i j * v j
    have hv' : v' ≠ 0 := by
      intro hzero
      apply hv
      funext i
      have hi : ∑ j : Fin d, T.mat i j * v' j = 0 := by simp [hzero]
      have hcalc : ∑ j : Fin d, T.mat i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * v k
            = ∑ j : Fin d, ∑ k : Fin d, (T.mat i j * T.inv j k) * v k := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ k : Fin d, (∑ j : Fin d, T.mat i j * T.inv j k) * v k := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [Finset.sum_mul]
          _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * v k := by
                apply Finset.sum_congr rfl; intro k _
                have h := congrFun (congrFun T.mul_inv i) k
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      rw [hcalc] at hi
      exact hi
    refine ⟨T.inverse.applyI p0, v', hv', fun k => ?_⟩
    have hpt : T.applyI (linePt (T.inverse.applyI p0) v' k) = linePt p0 v k := by
      rw [T.applyI_linePt]
      funext i
      unfold linePt
      have h1 : T.applyI (T.inverse.applyI p0) i = p0 i := by
        rw [T.inverse_applyI, T.applyI_symmI]
      have h2 : ∑ j : Fin d, T.mat i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.mat i j * ∑ l : Fin d, T.inv j l * v l
            = ∑ j : Fin d, ∑ l : Fin d, (T.mat i j * T.inv j l) * v l := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro l _; ring
          _ = ∑ l : Fin d, (∑ j : Fin d, T.mat i j * T.inv j l) * v l := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro l _
                rw [Finset.sum_mul]
          _ = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i l * v l := by
                apply Finset.sum_congr rfl; intro l _
                have h := congrFun (congrFun T.mul_inv i) l
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      dsimp only
      rw [h1, h2]
    exact (T.isObserver_iff_map X _).mpr (hpt ▸ hline k)

end UnimodularAffine

end AHSQ22
