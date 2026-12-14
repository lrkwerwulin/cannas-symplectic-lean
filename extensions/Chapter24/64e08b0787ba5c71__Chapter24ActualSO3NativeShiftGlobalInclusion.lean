import CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The genuine global inclusion of the original regular level, with its true
intrinsic differential and inherited smooth-map criterion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix IsManifold
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftLevelAtlas

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IS" =>
  (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
    (𝓘(ℝ,OrthogonalPlane x)))
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker
local instance levelRadiusModelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel r) := Prod.normedSpace
local instance levelNormalModelSpace (r : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel r a) := Prod.normedSpace

/-- Global smoothness of the original subtype inclusion, measured in the
actual normal-level atlas and the actual shifted-product smooth atlas. -/
theorem actualShiftLevelSubtype_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualShiftLevelChartedSpace A
    ContMDiff IL IS ∞ (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  intro z
  let P := actualShiftLevelSliceAt A z
  let C := actualShiftLevelChart P
  let L := (actualShiftLevelModelEquiv P).symm
  have hz : z ∈ C.source := actualShiftLevelChart_covers A z
  have hz' : C z ∈ C.target := C.map_source hz
  have hCmem : C ∈ maximalAtlas IL ∞ (ActualShiftedZero x) := by
    change chartAt ActualShiftLevelModel z ∈ _
    exact chart_mem_maximalAtlas z
  have hC : ContMDiffAt IL IL ∞ C z := contMDiffAt_of_mem_maximalAtlas hCmem hz
  have hL : ContDiff ℝ ∞ (L : ActualShiftLevelModel → P.K) := L.contDiff
  have hMap : MapsTo L C.target P.window := by
    intro u hu
    change u ∈ (actualShiftLevelChart P).target at hu
    rwa [actualShiftLevelChart_target] at hu
  have hInc : ContMDiffOn (𝓘(ℝ,P.K)) IS ∞ P.inc P.window :=
    actualShiftedSliceInclusion_smooth A P.radiusChart P.g
  have hLm : ContMDiffOn IL (𝓘(ℝ,P.K)) ∞ (L : ActualShiftLevelModel → P.K) C.target :=
    hL.contDiffOn.contMDiffOn
  have hCL : ContMDiffOn IL IS ∞ (P.inc ∘ L) C.target := hInc.comp hLm hMap
  have hN : ContMDiffAt IL IS ∞ (P.inc ∘ L) (C z) :=
    hCL.contMDiffAt (C.open_target.mem_nhds hz')
  apply (hN.comp z hC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hz] with w hw
  exact (congrArg Subtype.val (C.left_inv hw)).symm.trans
    (actualShiftLevelChart_symm_value P (C w) (C.map_source hw))

/-- No independent smoothness assumption on maps landing in the level:
if their original ambient values are smooth, the literal maps into these
normal-level charts are smooth. -/
theorem actualShiftLevel_contMDiff_of_subtype
    (A : NativeSO3CoadjointSpherePatch x hx)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (f : M → ActualShiftedZero x)
    (h : letI := actualCoadjointRotatedChartedSpace A
         ContMDiff I IS ∞ (Subtype.val ∘ f)) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff I IL ∞ f := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  intro a
  let P := actualShiftLevelSliceAt A (f a)
  let C := actualShiftLevelChart P
  let L := actualShiftLevelModelEquiv P
  let N := P.normal
  let J := 𝓘(ℝ,ActualShiftedNormalChartModel P.q x)
  let F := Subtype.val ∘ f
  have ha : f a ∈ C.source := actualShiftLevelChart_covers A (f a)
  have ha' : F a ∈ N.source := P.center_mem
  have hCmem : C ∈ maximalAtlas IL ∞ (ActualShiftedZero x) := by
    change chartAt ActualShiftLevelModel (f a) ∈ _
    exact chart_mem_maximalAtlas (f a)
  have hN : ContMDiffAt IS J ∞ N (F a) :=
    (actualNativeShiftedZeroChart_smooth A P.radiusChart P.g).contMDiffAt
      (N.open_source.mem_nhds ha')
  have hL : ContDiff ℝ ∞ (fun k : ActualShiftedNormalChartModel P.q x => L k.1.2) :=
    L.contDiff.comp ((contDiff_fst : ContDiff ℝ ∞
      (Prod.fst : ActualShiftedNormalChartModel P.q x → ActualAngularRadiusLevelModel P.q)).snd)
  have hL' : ContMDiff J IL ∞ (fun k : ActualShiftedNormalChartModel P.q x => L k.1.2) :=
    hL.contMDiff
  have hCF : ContMDiffAt I IL ∞ (C ∘ f) a :=
    (hL'.contMDiffAt.comp a (hN.comp a (h a)))
  have hS : ContMDiffAt IL IL ∞ C.symm (C (f a)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hCmem).contMDiffAt
      (C.open_target.mem_nhds (C.map_source ha))
  apply (hS.comp a hCF).congr_of_eventuallyEq
  have hOpen : IsOpen (F ⁻¹' N.source) := N.open_source.preimage h.continuous
  filter_upwards [hOpen.mem_nhds ha'] with b hb
  have hb' : f b ∈ C.source := by
    change f b ∈ (actualShiftLevelChart P).source
    rw [actualShiftLevelChart_source]
    exact hb
  exact (C.left_inv hb').symm

/-- The actual intrinsic differential, not a user-supplied identification
of the regular level tangent with an ambient kernel. -/
def actualShiftLevelSubtypeDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : ActualShiftLevelModel →L[ℝ] ActualShiftTangent x :=
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  mfderiv IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) z

/-- The true global inclusion derivative factors through the old local
inclusion by the derivative of the actual chart and its exact model change. -/
theorem actualShiftLevelSubtypeDerivative_chart (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    let P := actualShiftLevelSliceAt A z
    let C := actualShiftLevelChart P
    let L := (actualShiftLevelModelEquiv P).symm
    actualShiftLevelSubtypeDerivative A z =
      (actualShiftedSliceDerivative A P.radiusChart P.g (L (C z))).comp
        (L.toContinuousLinearMap.comp (mfderiv IL IL C z)) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  let P := actualShiftLevelSliceAt A z
  let C := actualShiftLevelChart P
  let L := (actualShiftLevelModelEquiv P).symm
  let K := 𝓘(ℝ,P.K)
  let f := (L : ActualShiftLevelModel → P.K) ∘ (C : ActualShiftedZero x → ActualShiftLevelModel)
  let k := f z
  have hz : z ∈ C.source := actualShiftLevelChart_covers A z
  have hk : k ∈ P.window := by
    have h := C.map_source hz
    change C z ∈ (actualShiftLevelChart P).target at h
    rwa [actualShiftLevelChart_target] at h
  have hCmem : C ∈ maximalAtlas IL ∞ (ActualShiftedZero x) := by
    change chartAt ActualShiftLevelModel z ∈ _
    exact chart_mem_maximalAtlas z
  have hC : MDifferentiableAt IL IL C z :=
    (contMDiffAt_of_mem_maximalAtlas hCmem hz).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IL K (L : ActualShiftLevelModel → P.K) (C z) :=
    L.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
  have hInc : MDifferentiableAt K IS P.inc k :=
    ((actualShiftedSliceInclusion_smooth A P.radiusChart P.g k hk).contMDiffAt
      ((actualShiftedSliceWindow_open A P.radiusChart P.g).mem_nhds hk)).mdifferentiableAt (by simp)
  have hLoc : (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) =ᶠ[𝓝 z] P.inc ∘ f := by
    filter_upwards [C.open_source.mem_nhds hz] with w hw
    exact (congrArg Subtype.val (C.left_inv hw)).symm.trans
      (actualShiftLevelChart_symm_value P (C w) (C.map_source hw))
  have hLf : mfderiv IL K (L : ActualShiftLevelModel → P.K) (C z) =
      L.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact L.toContinuousLinearMap.hasFDerivAt.fderiv
  change mfderiv IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) z =
    (actualShiftedSliceDerivative A P.radiusChart P.g k).comp
      (L.toContinuousLinearMap.comp (mfderiv IL IL C z))
  have hEq := Filter.EventuallyEq.mfderiv_eq (I := IL) (I' := IS) hLoc
  have hComp := mfderiv_comp (I := IL) (I' := K) (I'' := IS) z hInc (hL.comp z hC)
  have hCompL := mfderiv_comp (I := IL) (I' := IL) (I'' := K) z hL hC
  rw [hEq,hComp,hCompL,hLf]
  rfl

theorem actualShiftLevelSubtypeDerivative_injective (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : Injective (actualShiftLevelSubtypeDerivative A z) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  let P := actualShiftLevelSliceAt A z
  let C := actualShiftLevelChart P
  let L := (actualShiftLevelModelEquiv P).symm
  have hz : z ∈ C.source := actualShiftLevelChart_covers A z
  have hk : L (C z) ∈ P.window := by
    have h := C.map_source hz
    change C z ∈ (actualShiftLevelChart P).target at h
    rwa [actualShiftLevelChart_target] at h
  have hC : C.MDifferentiable IL IL := by
    change (chartAt ActualShiftLevelModel z).MDifferentiable IL IL
    exact mdifferentiable_chart z
  rw [actualShiftLevelSubtypeDerivative_chart A z]
  exact (actualShiftedSliceDerivative_injective A P.radiusChart P.g (L (C z)) hk).comp
    (L.injective.comp (hC.mfderiv_bijective hz).injective)

theorem actualShiftLevelSubtypeDerivative_range (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) :
    (actualShiftLevelSubtypeDerivative A z).toLinearMap.range =
      (actualNativeShiftDifferential A z.val).ker := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftLevel_isManifold A
  let P := actualShiftLevelSliceAt A z
  let C := actualShiftLevelChart P
  let L := (actualShiftLevelModelEquiv P).symm
  let k := L (C z)
  have hz : z ∈ C.source := actualShiftLevelChart_covers A z
  have hk : k ∈ P.window := by
    have h := C.map_source hz
    change C z ∈ (actualShiftLevelChart P).target at h
    rwa [actualShiftLevelChart_target] at h
  have hC : C.MDifferentiable IL IL := by
    change (chartAt ActualShiftLevelModel z).MDifferentiable IL IL
    exact mdifferentiable_chart z
  have hSurf : Surjective (L ∘ mfderiv IL IL C z) :=
    L.surjective.comp (hC.mfderiv_bijective hz).surjective
  have hInc : P.inc k = z.val :=
    (actualShiftLevelChart_symm_value P (C z) (C.map_source hz)).symm.trans
      (congrArg Subtype.val (C.left_inv hz))
  have hR := actualShiftedSliceDerivative_range_eq_kernel A P.radiusChart P.g P.radius_eq k hk
  change _ = (actualNativeShiftDifferential A (P.inc k)).ker at hR
  rw [hInc] at hR
  rw [actualShiftLevelSubtypeDerivative_chart A z,← hR]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨L (mfderiv IL IL C z w),rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := hSurf w
    refine ⟨u,?_⟩
    change actualShiftedSliceDerivative A P.radiusChart P.g k (L (mfderiv IL IL C z u)) = _
    rw [show L (mfderiv IL IL C z u) = w from hu]
    rfl

#print axioms actualShiftLevelSubtype_smooth
#print axioms actualShiftLevel_contMDiff_of_subtype
#print axioms actualShiftLevelSubtypeDerivative_chart
#print axioms actualShiftLevelSubtypeDerivative_injective
#print axioms actualShiftLevelSubtypeDerivative_range

end CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion
