import CannasHarness.Chapter17ActualHopfSmoothNativePrimitive

/-! Direct checks against native derivatives and literal points of
AddCircle(1) × S³ rather than an auxiliary tangent or quotient type. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfNativeClockDescent

def literalSheet (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) : HopfRealProduct :=
  ((z.1 : HopfUnitCircle), actualStereoFrom s hs z.2)

def literalOne (α : HopfNativeCotangentField) (s : ℝ) (hs : s^2=1)
    (z : HopfClockPlane) : HopfClockCovector :=
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (literalSheet s hs) z
  let A : HopfClockCovector := α (literalSheet s hs z)
  A.comp D

def literalTwo (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (z : HopfClockPlane) : HopfClockBilinear :=
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (literalSheet s hs) z
  let B : HopfClockBilinear := Ω (literalSheet s hs z)
  B.bilinearComp D D

def literalCyclicZero (B : HopfClockPlane → HopfClockBilinear) : Prop :=
  ∀ z u v w, fderiv ℝ B z u v w - fderiv ℝ B z v u w + fderiv ℝ B z w u v = 0

theorem raw_actual_atlas_inverse_derivative (a s : ℝ) (hs : s^2=1)
    (z : HopfClockPlane) (hz : z ∈ (hopfRealProductChart a s hs).target)
    (v : TangentSpace Iₚ (literalSheet s hs z)) :
    mfderiv I₀ Iₚ (literalSheet s hs) z
      (mfderiv Iₚ I₀ (hopfClockChartReadout a s hs) (literalSheet s hs z) v) = v :=
  congrArg (fun D : HopfClockPlane →L[ℝ] HopfClockPlane => D v)
    (hopfClockReadout_right_inverse_deriv a s hs hz)

theorem raw_actual_product_all_slots (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (literalTwo Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (literalTwo Ω (-1) actualSouthSign))
    (hk : ∀ q (u v : TangentSpace Iₚ q), Ω q u v = -Ω q v u)
    (hcN : literalCyclicZero (literalTwo Ω 1 actualNorthSign))
    (hcS : literalCyclicZero (literalTwo Ω (-1) actualSouthSign)) :
    ∃ α : (q : HopfUnitCircle × S3) → TangentSpace Iₚ q →L[ℝ] ℝ,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection α) ∧
      ∀ (s : ℝ) (hs : s^2=1) (z u v : HopfClockPlane),
        fderiv ℝ (literalOne α s hs) z u v - fderiv ℝ (literalOne α s hs) z v u =
          Ω (literalSheet s hs z)
            (mfderiv I₀ Iₚ (literalSheet s hs) z u)
            (mfderiv I₀ Iₚ (literalSheet s hs) z v) := by
  obtain ⟨α,ha,h⟩ := hopfActual_closed_twoTensor_has_native_smooth_primitive Ω hN hS hk hcN hcS
  refine ⟨α,ha,?_⟩
  intro s hs z u v
  have he := congrArg (fun B : HopfClockPlane → HopfClockBilinear => B z u v) (h s hs)
  rw [hopfClockSignedExteriorOne_slots, hopfClockPullback_slots] at he
  exact he

theorem raw_actual_cotangent_unique_from_sheets (α β : HopfNativeCotangentField)
    (h : ∀ (s : ℝ) (hs : s^2=1) (z w : HopfClockPlane),
      α (literalSheet s hs z) (mfderiv I₀ Iₚ (literalSheet s hs) z w) =
      β (literalSheet s hs z) (mfderiv I₀ Iₚ (literalSheet s hs) z w)) :
    α = β := by
  apply hopfClockNativeCovectorPullback_ext
  intro s hs
  funext z
  apply ContinuousLinearMap.ext
  intro w
  exact h s hs z w

#print axioms raw_actual_atlas_inverse_derivative
#print axioms raw_actual_product_all_slots
#print axioms raw_actual_cotangent_unique_from_sheets

end Audit.HopfNativeClockDescent
