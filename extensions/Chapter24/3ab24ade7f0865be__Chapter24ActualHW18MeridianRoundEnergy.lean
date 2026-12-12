import CannasHarness.Chapter24ActualHW18MeridianTangentFrame

/-! Derive the original unit spherical-pendulum energy from the actual
round metric on the meridian, in native cotangent momentum coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold InnerProductSpace
open Module Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance chap24RoundSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

private theorem actualMeridianTangentOrthogonal (t : AxialHeightDomain) (v : Model) :
    axialRadius t.val * (sphereInclusionDerivative (bandMeridian t) v) 0 +
      t.val * (sphereInclusionDerivative (bandMeridian t) v) 2 = 0 := by
  let q := bandMeridian t
  let x := sphereInclusionDerivative q v
  have hx : x ∈ (ℝ ∙ (q : Ambient))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) q]
    exact ⟨v,rfl⟩
  have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  rw [PiLp.inner_apply] at hh
  simp only [Real.inner_apply,Fin.sum_univ_three] at hh
  change axialRadius t.val * x 0 + 0 * x 1 + t.val * x 2 = 0 at hh
  simpa only [zero_mul,add_zero] using hh

theorem actualMeridianRoundMetric (t : AxialHeightDomain) (v w : Model) :
    ⟪sphereInclusionDerivative (bandMeridian t) v,sphereInclusionDerivative (bandMeridian t) w⟫_ℝ =
      (meridianFibreCoordinates t v).1 * (meridianFibreCoordinates t w).1 +
        (meridianFibreCoordinates t v).2 * (meridianFibreCoordinates t w).2 / (1 - t.val^2) := by
  let q := bandMeridian t
  let x := sphereInclusionDerivative q v
  let y := sphereInclusionDerivative q w
  let r := axialRadius t.val
  have hr : r ≠ 0 := (axialRadius_positive t).ne'
  have hrsq : r^2 = 1 - t.val^2 := axialRadius_sq t
  have hx : x 0 = -(t.val * x 2) / r := by
    apply (eq_div_iff hr).2
    have h := actualMeridianTangentOrthogonal t v
    change r * x 0 + t.val * x 2 = 0 at h
    nlinarith
  have hy : y 0 = -(t.val * y 2) / r := by
    apply (eq_div_iff hr).2
    have h := actualMeridianTangentOrthogonal t w
    change r * y 0 + t.val * y 2 = 0 at h
    nlinarith
  have hs : t.val^2 / r^2 + 1 = (r^2)⁻¹ := by
    field_simp [hr]
    linarith
  change ⟪x,y⟫_ℝ = x 1*y 1 + x 2*y 2/(1-t.val^2)
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  rw [hx,hy,← hrsq]
  calc
    _ = x 1 * y 1 + (t.val ^ 2 / r ^ 2 + 1) * (x 2 * y 2) := by
      simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
      ring
    _ = _ := by rw [hs]; ring

def IsNativeRoundCovectorDual (p : Phase) (v : Model) : Prop :=
  ∀ w : Model, (show ℝ from p.snd w) =
    ⟪sphereInclusionDerivative p.proj v,sphereInclusionDerivative p.proj w⟫_ℝ

theorem nativeRoundCovectorDual_unique (p : Phase) (v w : Model)
    (hv : IsNativeRoundCovectorDual p v) (hw : IsNativeRoundCovectorDual p w) : v = w := by
  let L := sphereInclusionDerivative p.proj
  have h : ⟪L v-L w,L v-L w⟫_ℝ = 0 := by
    rw [inner_sub_left,← map_sub]
    change ⟪L v,L (v-w)⟫_ℝ - ⟪L w,L (v-w)⟫_ℝ = 0
    rw [← hv (v-w),← hw (v-w),sub_self]
  exact (sphereInclusionDerivative_injective p.proj)
    (sub_eq_zero.mp (inner_self_eq_zero.mp h))

def nativeMeridianMetricDual (t : AxialHeightDomain) (j k : ℝ) : Model :=
  (meridianFibreCLE t).symm (j / axialRadius t.val,(1-t.val^2)*k)

@[simp] theorem nativeMeridianMetricDual_coordinates (t : AxialHeightDomain) (j k : ℝ) :
    meridianFibreCoordinates t (nativeMeridianMetricDual t j k) =
      (j / axialRadius t.val,(1-t.val^2)*k) := by
  rw [← meridianFibreCLE_apply]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem meridianTrueRoundCovectorDual (t : AxialHeightDomain) (j k : ℝ) :
    IsNativeRoundCovectorDual (meridianCotangentPoint t j k) (nativeMeridianMetricDual t j k) := by
  intro v
  change (j/axialRadius t.val)*(meridianFibreCoordinates t v).1 +
      k*(meridianFibreCoordinates t v).2 =
    ⟪sphereInclusionDerivative (bandMeridian t) (nativeMeridianMetricDual t j k),
      sphereInclusionDerivative (bandMeridian t) v⟫_ℝ
  rw [actualMeridianRoundMetric,nativeMeridianMetricDual_coordinates]
  have hd := (axialRadicand_positive t).ne'
  field_simp [hd]

def sphericalReducedHeightEnergy (j z k : ℝ) : ℝ :=
  ((1-z^2)*k^2 + j^2/(1-z^2))/2 + z

def sphericalEffectiveHeightPotential (j z : ℝ) : ℝ :=
  j^2/(2*(1-z^2)) + z

theorem actualMeridianEnergy_reduces (t : AxialHeightDomain) (j k : ℝ) (v : Model)
    (hv : IsNativeRoundCovectorDual (meridianCotangentPoint t j k) v) :
    ‖sphereInclusionDerivative (bandMeridian t) v‖^2/2 + axialHeight (bandMeridian t) =
      sphericalReducedHeightEnergy j t.val k := by
  have hv' := nativeRoundCovectorDual_unique _ _ _ hv (meridianTrueRoundCovectorDual t j k)
  subst v
  rw [bandMeridian_height,← real_inner_self_eq_norm_sq,actualMeridianRoundMetric,
    nativeMeridianMetricDual_coordinates]
  change ((j / axialRadius t.val) * (j / axialRadius t.val) +
      ((1-t.val^2)*k)*((1-t.val^2)*k)/(1-t.val^2))/2+t.val = _
  have hd := (axialRadicand_positive t).ne'
  have hJ : (j/axialRadius t.val)*(j/axialRadius t.val) = j^2/(1-t.val^2) := by
    rw [← pow_two,div_pow,axialRadius_sq]
  rw [hJ,sphericalReducedHeightEnergy]
  field_simp [hd]
  ring

#print axioms actualMeridianRoundMetric
#print axioms meridianTrueRoundCovectorDual
#print axioms actualMeridianEnergy_reduces
end CannasHarness.Smooth.Ch24HW18
