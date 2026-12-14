import CannasHarness.Chapter17ActualHopfCubeWedgeAndFaces

/-! Literal original native Ω under the actual cube in all slots,
with signed exterior as an honest alternating map and actual faces. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 50000

noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfActualCubeWedge

theorem raw_actual_mfderiv_in_every_wedge_slot (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hk : ∀ p (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u)
    (z u v w : HopfClockPlane) :
    let p := hopfCompactifiedCubeMap z
    let D := mfderiv I₀ Iₚ hopfCompactifiedCubeMap z
    hopfActualCubeBeta A Ω z ![u,v,w] =
      A p (D u) * Ω p (D v) (D w) - A p (D v) * Ω p (D u) (D w) +
        A p (D w) * Ω p (D u) (D v) :=
  hopfActualCubeBeta_actual_three_slots A Ω hk z u v w

#print axioms raw_actual_mfderiv_in_every_wedge_slot

theorem raw_actual_closed_input_wedge_exterior (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : ∀ p (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign))
    (z a b c d : HopfClockPlane) :
    ∃ α : HopfNativeCotangentField,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection α) ∧
      let P := hopfCompactifiedCubeMap
      let D := mfderiv I₀ Iₚ P z
      let C : HopfClockPlane → HopfClockPlane → ℝ := fun u v => Ω (P z) (D u) (D v)
      (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (hopfActualCubeBeta α Ω) z))
        ![a,b,c,d] = 2 * (C a b * C c d - C a c * C b d + C a d * C b c) := by
  obtain ⟨α,hα,_,h,_,_⟩ := hopfActualCubeBeta_exists_for_original_closed_input Ω hN hS hk hcN hcS
  exact ⟨α,hα,h z a b c d⟩

#print axioms raw_actual_closed_input_wedge_exterior

theorem raw_collapsed_spatial_and_paired_phase_faces (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hk : ∀ p (u v : TangentSpace Iₚ p), Ω p u v = - Ω p v u)
    (t a b c : ℝ) (x u v w : X3) (i : Fin 3) (hx : (x i)^2=1)
    (hu : u i=0) (hv : v i=0) (hw : w i=0) (q : Fin 3 → HopfClockPlane) :
    hopfActualCubeBeta A Ω (t,x) ![(a,u),(b,v),(c,w)] = 0 ∧
      hopfActualCubeBeta A Ω (1,x) q = hopfActualCubeBeta A Ω (0,x) q := by
  refine ⟨hopfActualCubeBeta_zero_on_spatial_face A Ω hk t a b c x u v w i hx hu hv hw,?_⟩
  exact congrArg (fun B : HopfClockAltThree => B q) (hopfActualCubeBeta_phase_faces_agree A Ω x)

#print axioms raw_collapsed_spatial_and_paired_phase_faces

end Audit.HopfActualCubeWedge
