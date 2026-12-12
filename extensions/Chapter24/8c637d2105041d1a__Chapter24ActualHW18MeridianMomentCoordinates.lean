import CannasHarness.Chapter24ActualHW18MeridianOrbit
import CannasHarness.Chapter24ActualHW18MeridianTangentFrame

/-! The unique genuine covector over the normalized meridian with specified
J and conjugate height momentum. The underlying equivariant coordinates
use evaluation on the actual tangent frame, not formal force variables. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

def meridianSliceHeight {j : ℝ} {hj : j ≠ 0} (p : ActualMeridianSlice hj) :
    AxialHeightDomain := (toAxialCoordinates (pendulumLevelBase hj p.val)).2

theorem meridianSlice_project {j : ℝ} {hj : j ≠ 0} (p : ActualMeridianSlice hj) :
    p.val.val.proj = bandMeridian (meridianSliceHeight p) := by
  let x := pendulumLevelBase hj p.val
  have h := congrArg Subtype.val (axialCoordinates_left x)
  change (fromAxialCoordinates (pendulumLevelAzimuth hj p.val,meridianSliceHeight p)).val =
    p.val.val.proj at h
  rw [p.property,actualMeridianGauge,sphereTurn_one] at h
  exact h.symm

def meridianCoheightVector (t : AxialHeightDomain) : Model :=
  (meridianFibreCLE t).symm (0,1)

def meridianCoheight {j : ℝ} {hj : j ≠ 0} (p : ActualMeridianSlice hj) : ℝ :=
  p.val.val.snd (meridianCoheightVector (meridianSliceHeight p))

def meridianLevelPoint {j : ℝ} (hj : j ≠ 0) (t : AxialHeightDomain) (k : ℝ) :
    ActualMeridianSlice hj := by
  let p : MomentumLevel j := ⟨meridianCotangentPoint t j k,meridianCotangentPoint_J t j k⟩
  have h : pendulumLevelBase hj p = fromAxialCoordinates (1,t) := by
    apply Subtype.ext
    change bandMeridian t = sphereTurn 1 (bandMeridian t)
    rw [sphereTurn_one]
  refine ⟨p,?_⟩
  unfold pendulumLevelAzimuth
  rw [h,axialCoordinates_right]

@[simp] theorem meridianLevelPoint_height {j : ℝ} (hj : j ≠ 0) (t : AxialHeightDomain) (k : ℝ) :
    meridianSliceHeight (meridianLevelPoint hj t k) = t := by
  have h : pendulumLevelBase hj (meridianLevelPoint hj t k).val = fromAxialCoordinates (1,t) := by
    apply Subtype.ext
    change bandMeridian t = sphereTurn 1 (bandMeridian t)
    rw [sphereTurn_one]
  unfold meridianSliceHeight
  rw [h,axialCoordinates_right]

@[simp] theorem meridianLevelPoint_coheight {j : ℝ} (hj : j ≠ 0) (t : AxialHeightDomain) (k : ℝ) :
    meridianCoheight (meridianLevelPoint hj t k) = k := by
  unfold meridianCoheight
  rw [meridianLevelPoint_height]
  change (((j / axialRadius t.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    k • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (meridianFibreCoordinates t))
      ((meridianFibreCLE t).symm (0,1)) = k
  rw [ContinuousLinearMap.comp_apply,← meridianFibreCLE_apply,ContinuousLinearEquiv.apply_symm_apply]
  change (j / axialRadius t.val) * 0 + k * 1 = k
  ring

theorem actualMeridianCovector_coordinates (t : AxialHeightDomain) (α : DualModel) (j : ℝ)
    (hJ : α (nativeAxialVelocity (bandMeridian t)) = j) :
    α =
      ((j / axialRadius t.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (α (meridianCoheightVector t)) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (meridianFibreCoordinates t) := by
  let e := meridianFibreCLE t
  let f := α.comp e.symm.toContinuousLinearMap
  let r := axialRadius t.val
  have hX : e (nativeAxialVelocity (bandMeridian t)) = (r,0) :=
    (meridianFibreCLE_apply _ _).trans (meridianFibreCoordinates_axial_generator t)
  have h₁ : f (r,0) = j := by
    rw [← hX]
    change α (e.symm (e (nativeAxialVelocity (bandMeridian t)))) = j
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hJ
  have hp : (r,(0 : ℝ)) = r • ((1,0) : ℝ × ℝ) := by
    apply Prod.ext
    · change r = r * 1
      ring
    · change 0 = r * 0
      ring
  have hr : r * f (1,0) = j := by
    rw [hp,map_smul] at h₁
    exact h₁
  have hy : f (1,0) = j / r := by
    apply (eq_div_iff (axialRadius_positive t).ne').2
    rw [mul_comm,hr]
  have hw (w : ℝ × ℝ) :
      f w = (j/r)*w.1 + (α (meridianCoheightVector t))*w.2 := by
    have h : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext
      · change w.1 = w.1 * 1 + w.2 * 0
        ring
      · change w.2 = w.1 * 0 + w.2 * 1
        ring
    calc
      f w = f (w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ)) := congrArg f h
      _ = _ := by
        rw [map_add,map_smul,map_smul,hy]
        change w.1 * (j/r) + w.2 * (α (meridianCoheightVector t)) = _
        ring
  apply ContinuousLinearMap.ext
  intro v
  calc
    α v = f (e v) := by
      change α v = α (e.symm (e v))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := hw (e v)

theorem meridianLevelPoint_inverse {j : ℝ} (hj : j ≠ 0) (p : ActualMeridianSlice hj) :
    meridianLevelPoint hj (meridianSliceHeight p) (meridianCoheight p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  let t := meridianSliceHeight p
  have ht : p.val.val.proj = bandMeridian t := meridianSlice_project p
  have hJ : (show DualModel from p.val.val.snd) (nativeAxialVelocity (bandMeridian t)) = j := by
    rw [← ht]
    exact p.val.property
  refine Bundle.TotalSpace.ext ht.symm ?_
  exact heq_of_eq (actualMeridianCovector_coordinates t p.val.val.snd j hJ).symm

def actualMeridianHeightMomentumEquiv {j : ℝ} (hj : j ≠ 0) :
    ActualMeridianSlice hj ≃ AxialHeightDomain × ℝ where
  toFun p := (meridianSliceHeight p,meridianCoheight p)
  invFun q := meridianLevelPoint hj q.1 q.2
  left_inv := meridianLevelPoint_inverse hj
  right_inv q := Prod.ext (meridianLevelPoint_height hj q.1 q.2) (meridianLevelPoint_coheight hj q.1 q.2)

#print axioms actualMeridianCovector_coordinates
#print axioms actualMeridianHeightMomentumEquiv
end CannasHarness.Smooth.Ch24HW18
