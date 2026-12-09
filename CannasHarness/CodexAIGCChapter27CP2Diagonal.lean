import CannasHarness.CodexAIGCUnnumbered27CP1MomentImage
import Mathlib.Analysis.Complex.Circle

/-! §27.3 PDF180:b004: literal diagonal torus action on CP² and normalized
two-component projective moment-coordinate formula. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch27CP2Moment
open Ch15ProjectiveCharts
open scoped Matrix
local notation "P" => CP 2
local notation "W" => Homogeneous 2
abbrev PhaseTorus := Circle × Circle

def phase (g : PhaseTorus) : Fin 3 → Circle := ![1,g.1,g.2]

@[simp] theorem phase_one (i : Fin 3) : phase 1 i = 1 := by
  fin_cases i <;> rfl
@[simp] theorem phase_mul (g h : PhaseTorus) (i : Fin 3) :
    phase (g*h) i = phase g i * phase h i := by
  fin_cases i <;> simp [phase]

def diagonal (g : PhaseTorus) : W →ₗ[ℂ] W where
  toFun v i := (phase g i : ℂ) * v i
  map_add' a b := by funext i; exact mul_add _ _ _
  map_smul' a b := by funext i; exact mul_left_comm _ _ _

private theorem diagonal_injective (g : PhaseTorus) : Function.Injective (diagonal g) := by
  intro v w h
  funext i
  exact mul_left_cancel₀ (Circle.coe_ne_zero (phase g i)) (congrFun h i)

def rotate (g : PhaseTorus) : P → P :=
  Projectivization.map (diagonal g) (diagonal_injective g)

theorem rotate_mk (g : PhaseTorus) (v : W) (hv : v ≠ 0) :
    rotate g (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (diagonal g v) (by simpa only [map_zero] using (diagonal_injective g).ne hv) :=
  Projectivization.map_mk _ _ _ _

theorem rotate_one (p : P) : rotate 1 p = p := by
  rw [← Projectivization.mk_rep p,rotate_mk]
  congr 1
  funext i
  change (phase 1 i : ℂ) * p.rep i = p.rep i
  simp

theorem rotate_mul (g h : PhaseTorus) (p : P) :
    rotate (g*h) p = rotate g (rotate h p) := by
  rw [← Projectivization.mk_rep p,rotate_mk,rotate_mk h,rotate_mk g]
  congr 1
  funext i
  change (phase (g*h) i : ℂ) * p.rep i = (phase g i : ℂ) * ((phase h i : ℂ) * p.rep i)
  rw [phase_mul,Circle.coe_mul,mul_assoc]

/-- The actual action of the two circles on the literal homogeneous quotient. -/
@[reducible] def markedTorusAction : MulAction PhaseTorus P where
  smul := rotate
  one_smul := rotate_one
  mul_smul := rotate_mul

private def denom (v : W) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2

private theorem denom_pos (v : W) (hv : v ≠ 0) : 0 < denom v := by
  unfold denom
  by_contra! h
  have h0 : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
  have h1 : ‖v 1‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
  have h2 : ‖v 2‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
  apply hv
  funext i
  fin_cases i
  · exact norm_eq_zero.mp h0
  · exact norm_eq_zero.mp h1
  · exact norm_eq_zero.mp h2

private def raw (v : W) : ℝ × ℝ :=
  (-(1/2) * (‖v 1‖ ^ 2 / denom v), -(1/2) * (‖v 2‖ ^ 2 / denom v))

/-- Exactly the two printed functions, on CP² itself, not on representatives. -/
def momentCoordinates : P → ℝ × ℝ :=
  Projectivization.lift (fun v => raw v.1) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at h
      exact a.2 h
    unfold raw denom
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)),
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))])

theorem momentCoordinates_mk (v : W) (hv : v ≠ 0) :
    momentCoordinates (Projectivization.mk ℂ v hv) =
      (-(1/2) * (‖v 1‖ ^ 2 / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)),
       -(1/2) * (‖v 2‖ ^ 2 / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2))) := rfl

theorem momentCoordinates_rotate (g : PhaseTorus) (p : P) :
    momentCoordinates (rotate g p) = momentCoordinates p := by
  rw [← Projectivization.mk_rep p,rotate_mk,momentCoordinates_mk,momentCoordinates_mk]
  have h (i : Fin 3) : ‖diagonal g p.rep i‖ = ‖p.rep i‖ := by
    change ‖(phase g i : ℂ) * p.rep i‖ = _
    rw [norm_mul,Circle.norm_coe,one_mul]
  simp only [h]

/-- The stabilizer on every representative: phases agree exactly on its
nonzero homogeneous coordinate support. -/
theorem rotate_mk_eq_iff (g : PhaseTorus) (v : W) (hv : v ≠ 0) :
    rotate g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔
      ∀ i j : Fin 3, v i ≠ 0 → v j ≠ 0 → phase g i = phase g j := by
  rw [rotate_mk,Projectivization.mk_eq_mk_iff' ℂ]
  constructor
  · rintro ⟨c,hc⟩ i j hi hj
    have H (k : Fin 3) (hk : v k ≠ 0) : (phase g k : ℂ) = c := by
      have h := congrFun hc k
      change c * v k = (phase g k : ℂ) * v k at h
      exact (mul_right_cancel₀ hk h).symm
    exact Subtype.ext ((H i hi).trans (H j hj).symm)
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hc
      exact hv (funext hc)
    refine ⟨(phase g i : ℂ),?_⟩
    funext j
    change (phase g i : ℂ) * v j = (phase g j : ℂ) * v j
    by_cases hj : v j = 0
    · simp [hj]
    · rw [h i j hi hj]


/-- The closed triangle of the printed map, given by its three halfspaces. -/
def triangle : Set (ℝ × ℝ) := {x | x.1 ≤ 0 ∧ x.2 ≤ 0 ∧ -(1/2 : ℝ) ≤ x.1 + x.2}

theorem momentCoordinates_range : Set.range momentCoordinates = triangle := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    rw [← Projectivization.mk_rep p,momentCoordinates_mk]
    let v := p.rep
    have hd := denom_pos v p.rep_nonzero
    have h1 : 0 ≤ ‖v 1‖ ^ 2 / denom v := div_nonneg (sq_nonneg _) hd.le
    have h2 : 0 ≤ ‖v 2‖ ^ 2 / denom v := div_nonneg (sq_nonneg _) hd.le
    have hs : (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) / denom v ≤ 1 :=
      (div_le_one hd).mpr (by unfold denom; nlinarith [sq_nonneg ‖v 0‖])
    rw [add_div] at hs
    change -(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v) ≤ 0 ∧
      -(1/2 : ℝ) * (‖v 2‖ ^ 2 / denom v) ≤ 0 ∧
      -(1/2 : ℝ) ≤ -(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v) +
        -(1/2 : ℝ) * (‖v 2‖ ^ 2 / denom v)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro hq
    change q.1 ≤ 0 ∧ q.2 ≤ 0 ∧ -(1/2 : ℝ) ≤ q.1 + q.2 at hq
    let r1 : ℝ := -2*q.1
    let r2 : ℝ := -2*q.2
    let r0 : ℝ := 1-r1-r2
    have h0 : 0 ≤ r0 := by dsimp [r0,r1,r2]; linarith [hq.2.2]
    have h1 : 0 ≤ r1 := by dsimp [r1]; linarith [hq.1]
    have h2 : 0 ≤ r2 := by dsimp [r2]; linarith [hq.2.1]
    let v : W := ![(Real.sqrt r0 : ℂ), (Real.sqrt r1 : ℂ), (Real.sqrt r2 : ℂ)]
    have sq (r : ℝ) (hr : 0 ≤ r) : ‖(Real.sqrt r : ℂ)‖ ^ 2 = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr]
    have hv0 : ‖v 0‖ ^ 2 = r0 := sq r0 h0
    have hv1 : ‖v 1‖ ^ 2 = r1 := sq r1 h1
    have hv2 : ‖v 2‖ ^ 2 = r2 := sq r2 h2
    have hd : denom v = 1 := by unfold denom; rw [hv0,hv1,hv2]; dsimp [r0]; ring
    have hv : v ≠ 0 := by
      intro h
      rw [h] at hd
      norm_num [denom] at hd
    refine ⟨Projectivization.mk ℂ v hv,?_⟩
    change (-(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v), -(1/2 : ℝ) * (‖v 2‖ ^ 2 / denom v)) = q
    rw [hd,hv1,hv2,div_one,div_one]
    apply Prod.ext <;> dsimp [r1,r2] <;> ring


private theorem phase_neg_ne_one : (-1 : Circle) ≠ 1 := by
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at hc

private theorem phases_separate {i j : Fin 3} (h : i ≠ j) :
    ∃ g : PhaseTorus, phase g i ≠ phase g j := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact ⟨(-1,1),Ne.symm phase_neg_ne_one⟩
  · exact ⟨(1,-1),Ne.symm phase_neg_ne_one⟩
  · exact ⟨(-1,1),phase_neg_ne_one⟩
  · exact (h rfl).elim
  · exact ⟨(-1,1),phase_neg_ne_one⟩
  · exact ⟨(1,-1),phase_neg_ne_one⟩
  · exact ⟨(-1,1),Ne.symm phase_neg_ne_one⟩
  · exact (h rfl).elim

private def axisVector (i : Fin 3) : W := Pi.single i 1
private theorem axisVector_ne_zero (i : Fin 3) : axisVector i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [axisVector] at he

def coordinatePoint (i : Fin 3) : P :=
  Projectivization.mk ℂ (axisVector i) (axisVector_ne_zero i)

/-- The literal fixed points are exactly the three printed coordinate lines. -/
theorem fixed_iff_coordinatePoint (p : P) :
    (∀ g : PhaseTorus, rotate g p = p) ↔ ∃ i : Fin 3, p = coordinatePoint i := by
  rw [← Projectivization.mk_rep p]
  let v := p.rep
  have hv : v ≠ 0 := p.rep_nonzero
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! hh; exact hv (funext hh)
    refine ⟨i,?_⟩
    change Projectivization.mk ℂ v hv = Projectivization.mk ℂ (axisVector i) (axisVector_ne_zero i)
    rw [Projectivization.mk_eq_mk_iff' ℂ]
    refine ⟨v i,?_⟩
    funext j
    by_cases hj : i = j
    · subst j
      simp [axisVector]
    · have hz : v j = 0 := by
        by_contra! hne
        obtain ⟨g,hg⟩ := phases_separate hj
        exact hg ((rotate_mk_eq_iff g v hv).mp (h g) i j hi hne)
      simp [axisVector,Pi.single_eq_of_ne (Ne.symm hj),hz]
  · rintro ⟨i,hi⟩ g
    rw [hi]
    apply (rotate_mk_eq_iff g (axisVector i) (axisVector_ne_zero i)).mpr
    intro j k hj hk
    have hji : j = i := by
      by_contra h
      exact hj (Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℂ) h 1)
    have hki : k = i := by
      by_contra h
      exact hk (Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℂ) h 1)
    rw [hji,hki]

theorem coordinatePoint_images :
    momentCoordinates (coordinatePoint 0) = (0,0) ∧
    momentCoordinates (coordinatePoint 1) = (-(1/2),0) ∧
    momentCoordinates (coordinatePoint 2) = (0,-(1/2)) := by
  simp only [coordinatePoint,momentCoordinates_mk]
  have hd (i j : Fin 3) (h : i ≠ j) : axisVector i j = 0 := Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℂ) h.symm 1
  have he (i : Fin 3) : axisVector i i = 1 := Pi.single_eq_same (M := fun _ : Fin 3 => ℂ) _ _
  rw [he 0,he 1,he 2,hd 0 1 (by decide),hd 0 2 (by decide),
    hd 1 0 (by decide),hd 1 2 (by decide),hd 2 0 (by decide),hd 2 1 (by decide)]
  norm_num

/-- If every homogeneous coordinate is nonzero, the action is free there. -/
theorem rotate_mk_eq_iff_of_all_nonzero (g : PhaseTorus) (v : W) (hv : v ≠ 0)
    (h₀ : v 0 ≠ 0) (h₁ : v 1 ≠ 0) (h₂ : v 2 ≠ 0) :
    rotate g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔ g = 1 := by
  constructor
  · intro h
    have he := (rotate_mk_eq_iff g v hv).mp h
    exact Prod.ext (he 1 0 h₁ h₀) (he 2 0 h₂ h₀)
  · rintro rfl
    exact rotate_one _

/-- Preimages of the open edge x=0 have the actual second-phase constraint. -/
theorem rotate_mk_eq_iff_edgeOne (g : PhaseTorus) (v : W) (hv : v ≠ 0)
    (h₀ : v 0 ≠ 0) (h₁ : v 1 = 0) (h₂ : v 2 ≠ 0) :
    rotate g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔ g.2 = 1 := by
  rw [rotate_mk_eq_iff]
  constructor
  · intro h
    exact h 2 0 h₂ h₀
  · intro h i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [phase]

/-- Preimages of the open edge y=0 have the actual first-phase constraint. -/
theorem rotate_mk_eq_iff_edgeTwo (g : PhaseTorus) (v : W) (hv : v ≠ 0)
    (h₀ : v 0 ≠ 0) (h₁ : v 1 ≠ 0) (h₂ : v 2 = 0) :
    rotate g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔ g.1 = 1 := by
  rw [rotate_mk_eq_iff]
  constructor
  · intro h
    exact h 1 0 h₁ h₀
  · intro h i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [phase]

/-- On the third open edge, the subgroup is the diagonal circle. -/
theorem rotate_mk_eq_iff_edgeZero (g : PhaseTorus) (v : W) (hv : v ≠ 0)
    (h₀ : v 0 = 0) (h₁ : v 1 ≠ 0) (h₂ : v 2 ≠ 0) :
    rotate g (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔ g.1 = g.2 := by
  rw [rotate_mk_eq_iff]
  constructor
  · intro h
    exact h 1 2 h₁ h₂
  · intro h i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [phase]


/-- Exact relation of each supporting line of the triangle to vanishing of
the corresponding homogeneous coordinate. -/
theorem momentCoordinates_boundary_iff (v : W) (hv : v ≠ 0) :
    let q := momentCoordinates (Projectivization.mk ℂ v hv)
    (q.1 = 0 ↔ v 1 = 0) ∧ (q.2 = 0 ↔ v 2 = 0) ∧
      (q.1 + q.2 = -(1/2 : ℝ) ↔ v 0 = 0) := by
  have hd := denom_pos v hv
  have hnorm (i : Fin 3) : ‖v i‖ ^ 2 = 0 ↔ v i = 0 := by
    rw [sq_eq_zero_iff,norm_eq_zero]
  change (-(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v) = 0 ↔ v 1 = 0) ∧
    (-(1/2 : ℝ) * (‖v 2‖ ^ 2 / denom v) = 0 ↔ v 2 = 0) ∧
    (-(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v) + -(1/2 : ℝ) * (‖v 2‖ ^ 2 / denom v) =
      -(1/2 : ℝ) ↔ v 0 = 0)
  refine ⟨?_,?_,?_⟩
  · rw [mul_eq_zero,div_eq_zero_iff,hnorm 1,or_iff_left hd.ne',or_iff_right (by norm_num)]
  · rw [mul_eq_zero,div_eq_zero_iff,hnorm 2,or_iff_left hd.ne',or_iff_right (by norm_num)]
  · rw [← hnorm 0]
    constructor
    · intro h
      field_simp [hd.ne'] at h
      unfold denom at h
      linarith
    · intro h
      field_simp [hd.ne']
      unfold denom
      linarith

#print axioms markedTorusAction
#print axioms momentCoordinates_mk
#print axioms momentCoordinates_rotate
#print axioms rotate_mk_eq_iff
#print axioms momentCoordinates_range
#print axioms fixed_iff_coordinatePoint
#print axioms coordinatePoint_images
#print axioms rotate_mk_eq_iff_of_all_nonzero
#print axioms rotate_mk_eq_iff_edgeOne
#print axioms rotate_mk_eq_iff_edgeTwo
#print axioms rotate_mk_eq_iff_edgeZero
#print axioms momentCoordinates_boundary_iff
end CannasHarness.Smooth.Ch27CP2Moment
