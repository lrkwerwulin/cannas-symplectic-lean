import CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
import CannasHarness.Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The original total-space gauge diffeomorphism for the genuine regular-level atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix IsManifold
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeDiffeomorph

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeShiftGaugeLocalSmooth Chapter24ActualSO3NativeShiftGaugeProduct
  Chapter24ActualSO3NativeShiftGaugeFrameSmooth Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth
  Chapter24ActualSO3NativeShiftLevelAtlas

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IRP" => (𝓘(ℝ,ℝ × ℝ))
local notation "IGP" => (ModelWithCorners.prod IG IRP)
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker

/-- The exact positive parameter region in the genuine ambient
SO(3) Gram manifold × the real radial plane. It has the stock open
submanifold structure, not another structure transported to the level. -/
def actualShiftGaugePositiveParams : TopologicalSpace.Opens ActualShiftGaugeAmbientParams :=
  ⟨actualShiftGaugeProductPositiveDomain,actualShiftGaugeProductPositiveDomain_open⟩

/-- Literal rebracketing of the same r>0 slot with the same certificate. -/
def actualShiftGaugeProductToOpenEquiv : ActualShiftGaugeProduct ≃ actualShiftGaugePositiveParams where
  toFun t := ⟨(t.1,(t.2.1.val,t.2.2)),t.2.1.property⟩
  invFun t := (t.val.1,⟨t.val.2.1,t.property⟩,t.val.2.2)
  left_inv t := by
    rcases t with ⟨g,⟨r,s⟩⟩
    rfl
  right_inv t := Subtype.ext rfl

def actualShiftGaugeOpenEquiv (hx : x ≠ 0) : ActualShiftedZero x ≃ actualShiftGaugePositiveParams :=
  (actualShiftGaugeProductEquiv hx).trans actualShiftGaugeProductToOpenEquiv

def actualShiftGaugeAmbientCoordinates (hx : x ≠ 0) (z : ActualShiftedZero x) :
    ActualShiftGaugeAmbientParams :=
  (actualShiftGaugeFrame hx z,(actualShiftGaugeRadius z,actualShiftGaugeRadialCovector z))

theorem actualShiftGaugeOpenEquiv_value (hx : x ≠ 0) (z : ActualShiftedZero x) :
    (actualShiftGaugeOpenEquiv hx z).val = actualShiftGaugeAmbientCoordinates hx z :=
  rfl

theorem actualShiftGaugeOpenEquiv_inverse_value (hx : x ≠ 0) (t : actualShiftGaugePositiveParams) :
    ((actualShiftGaugeOpenEquiv hx).symm t).val =
      actualShiftGaugeProductReconstructionFormula hx t.val :=
  (actualShiftGaugeProductReconstructionFormula_exact hx t.val t.property).symm

private theorem actualGaugeAmbientCoordinates_on_chart_target
    (A : NativeSO3CoadjointSpherePatch x hx) (P : ActualShiftLevelSliceSpec A) :
    ContMDiffOn IL IGP ∞ (actualShiftGaugeAmbientCoordinates hx ∘ (actualShiftLevelChart P).symm)
      (actualShiftLevelChart P).target := by
  let L := (actualShiftLevelModelEquiv P).symm
  let C := actualShiftLevelChart P
  let IK := 𝓘(ℝ,P.K)
  let F := actualShiftGaugeFrameOnSlice A P.radiusChart P.g P.radius_eq
  let R := actualShiftGaugeSliceRadialPair A P.radiusChart P.g
  have hLL : ContDiff ℝ ∞ (L : ActualShiftLevelModel → P.K) := L.contDiff
  have hL : ContMDiffOn IL IK ∞ L C.target := hLL.contDiffOn.contMDiffOn
  have hMap : MapsTo L C.target P.window := by
    intro u hu
    change u ∈ (actualShiftLevelChart P).target at hu
    rwa [actualShiftLevelChart_target] at hu
  have hF : ContMDiffOn IK IG ∞ F P.window :=
    actualShiftGaugeFrameOnSlice_smooth A P.radiusChart P.g P.radius_eq
  have hR : ContMDiffOn IK IRP ∞ R P.window :=
    (actualShiftGaugeSliceRadialPair_smooth A P.radiusChart P.g P.radius_eq).contMDiffOn
  have hFL : ContMDiffOn IL IG ∞ (F ∘ L) C.target := hF.comp hL hMap
  have hRL : ContMDiffOn IL IRP ∞ (R ∘ L) C.target := hR.comp hL hMap
  apply (hFL.prodMk hRL).congr
  intro u hu
  let k := L u
  have hk : k ∈ P.window := hMap hu
  let z : ActualShiftedZero x := ⟨P.inc k,
    actualShiftedSliceInclusion_zero A P.radiusChart P.g P.radius_eq k hk⟩
  have hZ : C.symm u = z := Subtype.ext (actualShiftLevelChart_symm_value P u hu)
  change actualShiftGaugeAmbientCoordinates hx (C.symm u) = (F k,R k)
  rw [hZ]
  exact Prod.ext (actualShiftGaugeFrameOnSlice_exact A P.radiusChart P.g P.radius_eq k hk).symm
    (actualShiftGaugeSliceRadialPair_exact A P.radiusChart P.g P.radius_eq k hk).symm

/-- Genuine forward smoothness measured in the actual native level charts. -/
theorem actualShiftGaugeAmbientCoordinates_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff IL IGP ∞ (actualShiftGaugeAmbientCoordinates hx) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  intro z
  let P := actualShiftLevelSliceAt A z
  let C := actualShiftLevelChart P
  have hz : z ∈ C.source := actualShiftLevelChart_covers A z
  have hM : C ∈ maximalAtlas IL ∞ (ActualShiftedZero x) := by
    change chartAt ActualShiftLevelModel z ∈ _
    exact chart_mem_maximalAtlas z
  have hC : ContMDiffAt IL IL ∞ C z := contMDiffAt_of_mem_maximalAtlas hM hz
  have hT : C z ∈ C.target := C.map_source hz
  have hF : ContMDiffAt IL IGP ∞ (actualShiftGaugeAmbientCoordinates hx ∘ C.symm) (C z) :=
    (actualGaugeAmbientCoordinates_on_chart_target A P).contMDiffAt (C.open_target.mem_nhds hT)
  apply (hF.comp z hC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hz] with w hw
  exact congrArg (actualShiftGaugeAmbientCoordinates hx) (C.left_inv hw).symm

theorem actualShiftGaugeOpenEquiv_forward_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff IL IGP ∞ (actualShiftGaugeOpenEquiv hx) := by
  letI := actualShiftLevelChartedSpace A
  apply (ContMDiff.subtypeVal_comp_iff actualShiftGaugePositiveParams (actualShiftGaugeOpenEquiv hx)).mp
  exact actualShiftGaugeAmbientCoordinates_smooth A

/-- Global native smoothness of the exact inverse, proved locally through
the same genuine native level charts. -/
theorem actualShiftGaugeOpenEquiv_inverse_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff IGP IL ∞ (actualShiftGaugeOpenEquiv hx).symm := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  intro t
  let R := (actualShiftGaugeOpenEquiv hx).symm
  let P := actualShiftLevelSliceAt A (R t)
  let C := actualShiftLevelChart P
  let U := actualShiftGaugeProductReconstructionSliceDomain A P.radiusChart P.g
  let D := (Subtype.val : actualShiftGaugePositiveParams → ActualShiftGaugeAmbientParams) ⁻¹' U
  let k := actualShiftGaugeProductReconstructionSliceCoordinate A P.radiusChart P.g
  let L := actualShiftLevelModelEquiv P
  let F := fun y : actualShiftGaugePositiveParams => L (k y.val)
  have hU : IsOpen U := actualShiftGaugeProductReconstructionSliceDomain_open A P.radiusChart P.g
  have hD : IsOpen D := hU.preimage continuous_subtype_val
  have hSource : (R t).val ∈ P.normal.source := P.center_mem
  have ht : t ∈ D := by
    change t.val ∈ U
    refine ⟨t.property,?_⟩
    change actualShiftGaugeProductReconstructionFormula hx t.val ∈ P.normal.source
    rw [← actualShiftGaugeOpenEquiv_inverse_value hx t]
    exact hSource
  have hSub : ContMDiff IGP IGP ∞
      (Subtype.val : actualShiftGaugePositiveParams → ActualShiftGaugeAmbientParams) :=
    contMDiff_subtype_val
  have hk : ContMDiffOn IGP (𝓘(ℝ,P.K)) ∞ (k ∘ Subtype.val) D :=
    (actualShiftGaugeProductReconstructionSliceCoordinate_smooth A P.radiusChart P.g).comp
      hSub.contMDiffOn (fun _ h => h)
  have hFOn : ContMDiffOn IGP IL ∞ F D := L.contDiff.contMDiff.comp_contMDiffOn hk
  have hF : ContMDiffAt IGP IL ∞ F t := hFOn.contMDiffAt (hD.mem_nhds ht)
  have hTarget (y : actualShiftGaugePositiveParams) (hy : y ∈ D) : F y ∈ C.target := by
    have hSlice := (actualShiftGaugeProductReconstructionSliceCoordinate_inverse
      A P.radiusChart P.g P.radius_eq y.val hy).1
    change F y ∈ (actualShiftLevelChart P).target
    rw [actualShiftLevelChart_target]
    change L.symm (L (k y.val)) ∈ P.window
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hSlice
  have hM : C ∈ maximalAtlas IL ∞ (ActualShiftedZero x) := by
    change chartAt ActualShiftLevelModel (R t) ∈ _
    exact chart_mem_maximalAtlas (R t)
  have hC : ContMDiffAt IL IL ∞ C.symm (F t) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hM).contMDiffAt (C.open_target.mem_nhds (hTarget t ht))
  apply (hC.comp t hF).congr_of_eventuallyEq
  filter_upwards [hD.mem_nhds ht] with y hy
  apply Subtype.ext
  have hyC := actualShiftLevelChart_symm_value P (F y) (hTarget y hy)
  have hSlice := (actualShiftGaugeProductReconstructionSliceCoordinate_inverse
    A P.radiusChart P.g P.radius_eq y.val hy).2
  change (R y).val = (C.symm (F y)).val
  rw [hyC]
  change (R y).val = P.inc (L.symm (L (k y.val)))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (actualShiftGaugeOpenEquiv_inverse_value hx y).trans hSlice.symm

/-- The genuine gauge is a diffeomorphism of the original five-dimensional
level onto the actual open positive-parameter part of SO(3) × ℝ². -/
def actualShiftGaugeOpenDiffeomorph (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    ActualShiftedZero x ≃ₘ⟮IL,IGP⟯ actualShiftGaugePositiveParams := by
  letI := actualShiftLevelChartedSpace A
  exact ⟨actualShiftGaugeOpenEquiv hx,
    actualShiftGaugeOpenEquiv_forward_smooth A,actualShiftGaugeOpenEquiv_inverse_smooth A⟩

#print axioms actualShiftGaugeProductToOpenEquiv
#print axioms actualShiftGaugeOpenEquiv_inverse_value
#print axioms actualShiftGaugeAmbientCoordinates_smooth
#print axioms actualShiftGaugeOpenEquiv_forward_smooth
#print axioms actualShiftGaugeOpenEquiv_inverse_smooth
#print axioms actualShiftGaugeOpenDiffeomorph

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeDiffeomorph
