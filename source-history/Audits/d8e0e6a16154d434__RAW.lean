import CannasHarness.Chapter17ActualHopfQuotientNativeObstruction

/-! Direct audit of actual cyclic slot naturality and of the original
complex Hopf quotient, its own atlas, and the real native field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "I𝒞" => 𝓘(ℝ,HopfComplexTwo)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfOriginalQuotient

theorem raw_hopf_original_two_slots_signed_naturality
    (B : HopfComplexTwo → HopfRealBilinear HopfComplexTwo)
    (T : HopfClockPlane → HopfComplexTwo) (z u v w : HopfClockPlane)
    (hT : ContDiffAt ℝ 2 T z) (hB : DifferentiableAt ℝ B (T z))
    (hk : ∀ a b, B (T z) a b = -B (T z) b a) :
    let P := fun y : HopfClockPlane =>
      (B (T y)).bilinearComp (fderiv ℝ T y) (fderiv ℝ T y)
    let D := fderiv ℝ T z
    fderiv ℝ P z u v w-fderiv ℝ P z v u w+fderiv ℝ P z w u v =
      fderiv ℝ B (T z) (D u) (D v) (D w) -
      fderiv ℝ B (T z) (D v) (D u) (D w) +
      fderiv ℝ B (T z) (D w) (D u) (D v) :=
  hopfReal_signed_two_exterior_natural B T z u v w hT hB hk

theorem raw_hopf_original_inverse_native_tangent_actual_bijective (p : HopfRealProduct) :
    Bijective (mfderiv Iₚ I𝒞 hopfRealProductDiffeomorph.symm p :
      TangentSpace Iₚ p →L[ℝ] TangentSpace I𝒞 (hopfRealProductDiffeomorph.symm p)) :=
  hopfProductNativeInverseDeriv_bijective p

theorem raw_hopf_original_quotient_no_native_smooth_closed_skew_nondegenerate
    (Ω : (q : ActualHopfSurface) → TangentSpace I𝒞 q →L[ℝ] TangentSpace I𝒞 q →L[ℝ] ℝ)
    (hk : ∀ (q : ActualHopfSurface) (u v : TangentSpace I𝒞 q), Ω q u v = -Ω q v u) :
    let B : ℝ → HopfComplexTwo → HopfRealBilinear HopfComplexTwo := fun a w =>
      let C := (hopfComplexChart a).symm
      let D : HopfComplexTwo →L[ℝ] HopfComplexTwo := mfderiv I𝒞 I𝒞 C w
      let A : HopfRealBilinear HopfComplexTwo := Ω (C w)
      A.bilinearComp D D
    (∀ a : ℝ, ContDiffOn ℝ ∞ (B a) (hopfComplexChart a).target) →
    (∀ (a : ℝ) (w : HopfComplexTwo), w ∈ (hopfComplexChart a).target →
      ∀ u v e : HopfComplexTwo,
        fderiv ℝ (B a) w u v e-fderiv ℝ (B a) w v u e+fderiv ℝ (B a) w e u v = 0) →
    ¬ (∀ (q : ActualHopfSurface) (u : TangentSpace I𝒞 q),
      (∀ v : TangentSpace I𝒞 q, Ω q u v=0) → u=0) := by
  intro B hS hC
  exact hopfOriginalActualDilationQuotient_no_native_nondegenerate_closed_twoTensor Ω hS hk hC

#print axioms raw_hopf_original_two_slots_signed_naturality
#print axioms raw_hopf_original_inverse_native_tangent_actual_bijective
#print axioms raw_hopf_original_quotient_no_native_smooth_closed_skew_nondegenerate

end Audit.HopfOriginalQuotient
