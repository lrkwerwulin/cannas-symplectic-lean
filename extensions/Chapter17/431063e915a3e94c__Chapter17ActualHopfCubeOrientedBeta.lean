import CannasHarness.Chapter17ActualHopfCubePfaffianSign

/-! One constant sign normalizes the same actual smooth beta. The
signed native exterior is strictly positive only on the spatial
interior; it is weakly nonnegative on the closed box. Both verified
face identities survive. This is not a finite-grid Stokes result. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "Iₚ" => hopfRealProductModel

def hopfActualCubeOrientedBeta (ε : ℝ) (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (z : HopfClockPlane) : HopfClockAltThree :=
  ε • hopfActualCubeBeta A Ω z

def hopfCubeClockTopDensity (B : HopfClockPlane → HopfClockAltThree)
    (z : HopfClockPlane) : ℝ :=
  hopfClockSignedExteriorThree B z hopfCubeClockBasis

theorem hopfClockSignedExteriorThree_smul_const (B : HopfClockPlane → HopfClockAltThree)
    (hB : ContDiff ℝ ∞ B) (ε : ℝ) (z : HopfClockPlane) :
    hopfClockSignedExteriorThree (fun w => ε • B w) z =
      ε • hopfClockSignedExteriorThree B z := by
  have hD : DifferentiableAt ℝ B z := hB.differentiable (by simp) z
  have hd : fderiv ℝ (fun w => ε • B w) z = ε • fderiv ℝ B z :=
    (hD.hasFDerivAt.const_smul ε).fderiv
  simp only [hopfClockSignedExteriorThree,hd,ContinuousAlternatingMap.alternatizeUncurryFin_smul]

theorem hopfActualCubeOrientedBeta_density (ε : ℝ) (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField) (hB : ContDiff ℝ ∞ (hopfActualCubeBeta A Ω))
    (hExt : ∀ z a b c d,
      hopfClockSignedExteriorThree (hopfActualCubeBeta A Ω) z ![a,b,c,d] =
        2 * hopfClockOrderedPfaffian (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z) a b c d)
    (z : HopfClockPlane) :
    hopfCubeClockTopDensity (hopfActualCubeOrientedBeta ε A Ω) z =
      2 * (ε * hopfActualCubeOrderedPfaffian Ω z) := by
  have he : hopfCubeClockBasis =
      ![hopfCubeClockBasis 0,hopfCubeClockBasis 1,hopfCubeClockBasis 2,hopfCubeClockBasis 3] := by
    funext i
    fin_cases i <;> rfl
  change hopfClockSignedExteriorThree (fun w => ε • hopfActualCubeBeta A Ω w) z
    hopfCubeClockBasis = _
  rw [hopfClockSignedExteriorThree_smul_const _ hB,ContinuousAlternatingMap.smul_apply]
  rw [he,hExt]
  unfold hopfActualCubeOrderedPfaffian
  rw [smul_eq_mul]
  ring

theorem hopfActualCube_has_oriented_native_beta (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hSkew : HopfNativeFiberSkew Ω) (hNondeg : HopfNativeFiberNondegenerate Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ (A : HopfNativeCotangentField) (ε : ℝ),
      (ε=1 ∨ ε = -1) ∧
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) ∧
      ContDiff ℝ ∞ (hopfActualCubeOrientedBeta ε A Ω) ∧
      (∀ z, hopfCubeClockTopDensity (hopfActualCubeOrientedBeta ε A Ω) z =
        2 * (ε * hopfActualCubeOrderedPfaffian Ω z)) ∧
      (∀ z, z.2 ∈ HopfSpatialOpenCube →
        0 < hopfCubeClockTopDensity (hopfActualCubeOrientedBeta ε A Ω) z) ∧
      (∀ z, z.2 ∈ HopfSpatialClosedCube →
        0 ≤ hopfCubeClockTopDensity (hopfActualCubeOrientedBeta ε A Ω) z) ∧
      (∀ (t a b c : ℝ) (x u v w : X3) (i : Fin 3), (x i)^2=1 → u i=0 → v i=0 → w i=0 →
        hopfActualCubeOrientedBeta ε A Ω (t,x) ![(a,u),(b,v),(c,w)] = 0) ∧
      ∀ x : X3, hopfActualCubeOrientedBeta ε A Ω (1,x) =
        hopfActualCubeOrientedBeta ε A Ω (0,x) := by
  obtain ⟨A,hA,hB,hE,hsp,hph⟩ :=
    hopfActualCubeBeta_exists_for_original_closed_input Ω hN hS hSkew hcN hcS
  obtain ⟨ε,hε,hpos,hnn⟩ := hopfActualCubeOrderedPfaffian_orient Ω hN hS hSkew hNondeg hcN hcS
  have hD := hopfActualCubeOrientedBeta_density ε A Ω hB hE
  refine ⟨A,ε,hε,hA,ContDiff.const_smul ε hB,hD,?_,?_,?_,?_⟩
  · intro z hz
    rw [hD]
    exact mul_pos (by norm_num) (hpos z hz)
  · intro z hz
    rw [hD]
    exact mul_nonneg (by norm_num) (hnn z hz)
  · intro t a b c x u v w i hi hu hv hw
    rw [hopfActualCubeOrientedBeta,ContinuousAlternatingMap.smul_apply,
      hsp t a b c x u v w i hi hu hv hw,smul_zero]
  · intro x
    exact congrArg (fun B : HopfClockAltThree => ε • B) (hph x)

#print axioms hopfClockSignedExteriorThree_smul_const
#print axioms hopfActualCubeOrientedBeta_density
#print axioms hopfActualCube_has_oriented_native_beta

end CannasHarness.Ch17ActualHopf
