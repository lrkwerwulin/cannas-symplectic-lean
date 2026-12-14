import CannasHarness.Chapter17ActualHopfClockWedgeSignedExterior
import CannasHarness.Chapter17ActualHopfCubeNativeBoundaryAndRank

/-! The literal beta = P*alpha wedge P*Omega of the original Hopf
cube, with its actual native exterior and the two distinct geometric
boundary cancellations. No finite-grid or integral theorem is invoked. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff Manifold
open Function

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfActualCubeBeta (A : HopfNativeCotangentField) (Ω : HopfProductNativeBilinearField) :
    HopfClockPlane → HopfClockAltThree :=
  hopfClockOneWedgeTwo (hopfNativeCovectorAlong A hopfCompactifiedCubeMap)
    (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap)

theorem hopfActualCubePulledTwo_skew (Ω : HopfProductNativeBilinearField)
    (hΩ : HopfNativeFiberSkew Ω) (z u v : HopfClockPlane) :
    hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z u v =
      -hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z v u :=
  hΩ (hopfCompactifiedCubeMap z) (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z u)
    (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z v)

theorem hopfActualCubeBeta_actual_three_slots (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hΩ : HopfNativeFiberSkew Ω)
    (z u v w : HopfClockPlane) :
    let q := hopfCompactifiedCubeMap z
    let D := mfderiv I₀ Iₚ hopfCompactifiedCubeMap z
    hopfActualCubeBeta A Ω z ![u,v,w] =
      A q (D u) * Ω q (D v) (D w) - A q (D v) * Ω q (D u) (D w) +
        A q (D w) * Ω q (D u) (D v) :=
  hopfClockOneWedgeTwo_slots (hopfNativeCovectorAlong A hopfCompactifiedCubeMap)
    (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap) z u v w
    (hopfActualCubePulledTwo_skew Ω hΩ z)

theorem hopfActualCubePulledTwo_zero_on_spatial_face (Ω : HopfProductNativeBilinearField)
    (hΩ : HopfNativeFiberSkew Ω) (t b c : ℝ) (x v w : X3) (i : Fin 3)
    (hx : (x i)^2=1) (hv : v i=0) (hw : w i=0) :
    hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap (t,x) (b,v) (c,w) = 0 := by
  let p := hopfCompactifiedCubeMap (t,x)
  let D := mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x)
  let e : TangentSpace Iₚ p := D (1,0)
  have he : Ω p e e = 0 := by linarith only [hΩ p e e]
  rw [hopfNativeBilinearAlong_slots,
    hopfCompactifiedCubeMap_face_tangent_rank_one t b x v i hx hv,
    hopfCompactifiedCubeMap_face_tangent_rank_one t c x w i hx hw]
  change Ω p (b • e) (c • e) = 0
  simp [map_smul,smul_apply,smul_eq_mul,he]

theorem hopfActualCubeBeta_zero_on_spatial_face (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hΩ : HopfNativeFiberSkew Ω)
    (t a b c : ℝ) (x u v w : X3) (i : Fin 3)
    (hx : (x i)^2=1) (hu : u i=0) (hv : v i=0) (hw : w i=0) :
    hopfActualCubeBeta A Ω (t,x) ![(a,u),(b,v),(c,w)] = 0 := by
  rw [hopfActualCubeBeta,
    hopfClockOneWedgeTwo_slots _ _ (t,x) (a,u) (b,v) (c,w) (hopfActualCubePulledTwo_skew Ω hΩ (t,x)),
    hopfActualCubePulledTwo_zero_on_spatial_face Ω hΩ t b c x v w i hx hv hw,
    hopfActualCubePulledTwo_zero_on_spatial_face Ω hΩ t a c x u w i hx hu hw,
    hopfActualCubePulledTwo_zero_on_spatial_face Ω hΩ t a b x u v i hx hu hv]
  ring

theorem hopfActualCubePulledOne_periodOne (A : HopfNativeCotangentField) (z : HopfClockPlane) :
    hopfNativeCovectorAlong A hopfCompactifiedCubeMap (hopfClockShift z) =
      hopfNativeCovectorAlong A hopfCompactifiedCubeMap z := by
  let C (p : HopfRealProduct) : HopfClockCovector := A p
  let D (p : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap p
  have hA := congrArg C (hopfCompactifiedCubeMap_periodOne z)
  have hD : D (hopfClockShift z) = D z := hopfCompactifiedCubeMap_native_periodOne z
  change (C (hopfCompactifiedCubeMap (hopfClockShift z))).comp (D (hopfClockShift z)) =
    (C (hopfCompactifiedCubeMap z)).comp (D z)
  rw [hA,hD]

theorem hopfActualCubePulledTwo_periodOne (Ω : HopfProductNativeBilinearField) (z : HopfClockPlane) :
    hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap (hopfClockShift z) =
      hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z := by
  let C (p : HopfRealProduct) : HopfClockBilinear := Ω p
  let D (p : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap p
  have hC := congrArg C (hopfCompactifiedCubeMap_periodOne z)
  have hD : D (hopfClockShift z) = D z := hopfCompactifiedCubeMap_native_periodOne z
  change (C (hopfCompactifiedCubeMap (hopfClockShift z))).bilinearComp
      (D (hopfClockShift z)) (D (hopfClockShift z)) =
    (C (hopfCompactifiedCubeMap z)).bilinearComp (D z) (D z)
  rw [hC,hD]

theorem hopfActualCubeBeta_phase_faces_agree (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (x : X3) :
    hopfActualCubeBeta A Ω (1,x) = hopfActualCubeBeta A Ω (0,x) := by
  have h : hopfClockShift (0,x) = (1,x) := by simp [hopfClockShift]
  rw [← h]
  simp only [hopfActualCubeBeta,hopfClockOneWedgeTwo,
    hopfActualCubePulledOne_periodOne,hopfActualCubePulledTwo_periodOne]

theorem hopfActualCubeBeta_smooth_and_exterior (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hΩ : HopfNativeFiberSkew Ω)
    (hA : ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A))
    (hExt : ∀ (s : ℝ) (hs : s^2=1),
      hopfClockSignedExteriorOne (hopfClockNativeCovectorPullback A s hs) = hopfClockPullback Ω s hs) :
    ContDiff ℝ ∞ (hopfActualCubeBeta A Ω) ∧
      ∀ z a b c d : HopfClockPlane,
        hopfClockSignedExteriorThree (hopfActualCubeBeta A Ω) z ![a,b,c,d] =
          2 * hopfClockOrderedPfaffian (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z) a b c d := by
  let B := hopfNativeCovectorAlong A hopfCompactifiedCubeMap
  let C := hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap
  obtain ⟨hB,hBC,hC,hClosed⟩ := hopfActualCube_same_native_primitive_pullback A Ω hA hExt
  exact ⟨hopfClockOneWedgeTwo_contDiff B C hB hC, fun z a b c d =>
    hopfClockWedge_exterior_two_pfaffian B C hB hC (hopfActualCubePulledTwo_skew Ω hΩ)
      hBC hClosed z a b c d⟩

theorem hopfActualCubeBeta_exists_for_original_closed_input (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hΩ : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ A : HopfNativeCotangentField,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) ∧
      ContDiff ℝ ∞ (hopfActualCubeBeta A Ω) ∧
      (∀ z a b c d : HopfClockPlane,
        hopfClockSignedExteriorThree (hopfActualCubeBeta A Ω) z ![a,b,c,d] =
          2 * hopfClockOrderedPfaffian (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z) a b c d) ∧
      (∀ (t a b c : ℝ) (x u v w : X3) (i : Fin 3), (x i)^2=1 → u i=0 → v i=0 → w i=0 →
        hopfActualCubeBeta A Ω (t,x) ![(a,u),(b,v),(c,w)] = 0) ∧
      ∀ x : X3, hopfActualCubeBeta A Ω (1,x) = hopfActualCubeBeta A Ω (0,x) := by
  obtain ⟨A,hA,he⟩ := hopfActual_closed_twoTensor_has_native_smooth_primitive Ω hN hS hΩ hcN hcS
  have h := hopfActualCubeBeta_smooth_and_exterior A Ω hΩ hA he
  exact ⟨A,hA,h.1,h.2,hopfActualCubeBeta_zero_on_spatial_face A Ω hΩ,
    hopfActualCubeBeta_phase_faces_agree A Ω⟩

#print axioms hopfActualCubeBeta_actual_three_slots
#print axioms hopfActualCubePulledTwo_zero_on_spatial_face
#print axioms hopfActualCubeBeta_zero_on_spatial_face
#print axioms hopfActualCubePulledOne_periodOne
#print axioms hopfActualCubePulledTwo_periodOne
#print axioms hopfActualCubeBeta_phase_faces_agree
#print axioms hopfActualCubeBeta_smooth_and_exterior
#print axioms hopfActualCubeBeta_exists_for_original_closed_input

end CannasHarness.Ch17ActualHopf
