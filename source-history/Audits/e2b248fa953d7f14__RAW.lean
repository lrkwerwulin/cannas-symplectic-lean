import CannasHarness.Chapter17ActualHopfCubeNativeExactPullback

/-! Direct checks of the signed slots, the actual native tensors of the
same Hopf cube, and the literal cyclic sum of their real derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 50000

noncomputable section
open Function
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfCubeExactPullback

theorem raw_d_one_natural (A : HopfClockPlane → HopfClockCovector)
    (T : HopfClockPlane → HopfClockPlane) (z u v : HopfClockPlane)
    (hT : ContDiffAt ℝ 2 T z) (hA : DifferentiableAt ℝ A (T z)) :
    let F : HopfClockPlane → HopfClockCovector := fun p => (A (T p)).comp (fderiv ℝ T p)
    fderiv ℝ F z u v - fderiv ℝ F z v u =
      fderiv ℝ A (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) -
      fderiv ℝ A (T z) (fderiv ℝ T z v) (fderiv ℝ T z u) :=
  congrArg (fun B : HopfClockBilinear => B u v)
    (hopfSignedExteriorOne_plain_pull_naturality A T z hT hA)

#print axioms raw_d_one_natural

def rawCubeOne (A : HopfNativeCotangentField) (z : HopfClockPlane) : HopfClockCovector :=
  let P := hopfCompactifiedCubeMap
  let J : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  let A₀ : HopfClockCovector := A (P z)
  A₀.comp J

def rawCubeTwo (Ω : HopfProductNativeBilinearField) (z : HopfClockPlane) : HopfClockBilinear :=
  let P := hopfCompactifiedCubeMap
  let J : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  let Ω₀ : HopfClockBilinear := Ω (P z)
  Ω₀.bilinearComp J J

theorem raw_same_cotangent_actual_slots (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField)
    (hA : ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A))
    (he : ∀ (s : ℝ) (hs : s^2=1),
      hopfClockSignedExteriorOne (hopfClockNativeCovectorPullback A s hs) =
        hopfClockPullback Ω s hs) (z u v : HopfClockPlane) :
    fderiv ℝ (rawCubeOne A) z u v - fderiv ℝ (rawCubeOne A) z v u =
      Ω (hopfCompactifiedCubeMap z)
        (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z u) (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z v) := by
  have h := (hopfActualCube_same_native_primitive_pullback A Ω hA he).2.1
  have he₀ := congrArg (fun F : HopfClockPlane → HopfClockBilinear => F z u v) h
  rw [hopfClockSignedExteriorOne_slots,hopfNativeBilinearAlong_slots] at he₀
  exact he₀

#print axioms raw_same_cotangent_actual_slots

theorem raw_actual_closed_input_no_primitive_hypothesis (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : ∀ q (u v : TangentSpace Iₚ q), Ω q u v = -Ω q v u)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    (∃ A : HopfNativeCotangentField,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) ∧
        ContDiff ℝ ∞ (rawCubeOne A) ∧
        ∀ z u v : HopfClockPlane,
          fderiv ℝ (rawCubeOne A) z u v - fderiv ℝ (rawCubeOne A) z v u = rawCubeTwo Ω z u v) ∧
      ContDiff ℝ ∞ (rawCubeTwo Ω) ∧
      ∀ z u v w : HopfClockPlane,
        fderiv ℝ (rawCubeTwo Ω) z u v w - fderiv ℝ (rawCubeTwo Ω) z v u w +
          fderiv ℝ (rawCubeTwo Ω) z w u v = 0 := by
  obtain ⟨A,hA,ha,he,hw,hc⟩ :=
    hopfActualCube_literal_closed_twoTensor_pullback_is_exact Ω hN hS hk hcN hcS
  refine ⟨⟨A,hA,ha,?_⟩,hw,hc⟩
  intro z u v
  have h := congrArg (fun F : HopfClockPlane → HopfClockBilinear => F z u v) he
  rw [hopfClockSignedExteriorOne_slots] at h
  exact h

#print axioms raw_actual_closed_input_no_primitive_hypothesis

end Audit.HopfCubeExactPullback
