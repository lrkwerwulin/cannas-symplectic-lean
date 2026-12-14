import CannasHarness.Chapter30ActualRankOneOriginalRawFlowTube

/-! Original rank-one proper free band, including genuine same-level
native diffeomorphisms and the true left phase equivariance. No signed
symplectic coupling normal form is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4250000
noncomputable section
open Set Function Topology TopologicalSpace Metric Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch30ActualFreeOriginalReduction Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction
open Ch30NativeChern Ch27NativeCompactFlow CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance actualTubeFreeStockCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (show RealCoordinates (2*n)→L[ℝ](CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))

local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "L" => ActualNativeFixedLevel μ c
local notation "hν" => actual_rank_one_original_tube_clock_smooth hμ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C : CFlow)))
local notation:max "Band(" C ")" => bookNativeActualMomentBand ν (ContMDiff.continuous hν) (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C : CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "QAt(" t ")" => ActualNativeFixedLevel μ (level(t))

omit [ChartedSpace ES M] [IsManifold IS ∞ M] [T2Space M] in
private theorem actual_proper_scalar_sigmaCompact (f : M→ℝ) (hP : IsProperMap f) :
    SigmaCompactSpace M := by
  refine SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨fun j=>f⁻¹' compactCovering ℝ j,fun j=>hP.isCompact_preimage (isCompact_compactCovering ℝ j),?_⟩
  rw [← preimage_iUnion,iUnion_compactCovering,preimage_univ]

include hμ hR in
/-- Actual compact support and joint smooth completeness are derived
from the original proper map, not ambient compactness or an assumed field. -/
theorem exists_actual_rank_one_original_proper_transverse_complete_flow (hP : IsProperMap μ) :
    Nonempty CFlow := by
  have hP' := actual_rank_one_original_tube_clock_proper (M:=M) c hP
  letI : SigmaCompactSpace M := actual_proper_scalar_sigmaCompact ν hP'
  apply exists_actual_native_proper_transverse_complete_flow ψ ν hν hP'
    (actual_rank_one_original_tube_clock_action hμ c)
  intro x
  have hx : μ x.val=c := (actual_rank_one_original_tube_clock_zero c x.val).mp x.property
  exact (actual_rank_one_original_tube_clock_regular_iff hμ c x.val).mpr (hR ⟨x.val,hx⟩)

omit [T2Space M] in
include hμ in
/-- The constructed invariant field has exact uncut velocity +1 on
every point of the actual small original open band. -/
theorem actual_rank_one_proper_flow_band_unit_transverse (C : CFlow) (x : Band(C)) :
    actualTubeScalarDerivative (E:=ES) ν x.val (C.field.atPoint x.val)=1 := by
  rw [C.scalarODE]
  apply C.bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
  exact ⟨x.property.1.le,x.property.2.le⟩

omit [T2Space M] in
include hμ in
theorem actual_rank_one_proper_flow_band_original_regularity (C : CFlow) (x : Band(C)) :
    Surjective (show ES→L[ℝ]TD from mfderiv IS Iμ μ x.val) :=
  (actual_rank_one_original_tube_clock_regular_iff hμ c x.val).mp
    (surjective_iff_hasRightInverse.mpr ⟨fun r=>r • C.field.atPoint x.val,fun r=>by
      rw [map_smul,actual_rank_one_proper_flow_band_unit_transverse hμ c C x,smul_eq_mul,mul_one]⟩)

theorem actual_rank_one_proper_flow_raw_equivariant (C : CFlow) (g : G) (z : L) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    (actualRankOneOriginalRawFlowTube hμ c hR C).map (actualOriginalFreeLevelAction hμ c (g,z),t)=
      ψ.action g ((actualRankOneOriginalRawFlowTube hμ c hR C).map (z,t)) :=
  C.equivariantFlow g z.val t.val

omit [T2Space M] in
include hμ in
/-- Freeness on the whole actual open band is deduced from the true
inverse flow and original zero-level freeness. No open-stratum
hypothesis is imposed. -/
theorem actual_rank_one_proper_flow_band_original_free (C : CFlow)
    (hFree : ∀ z : L,ψ.stabilizer z.val=⊥) (x : Band(C)) :
    ψ.stabilizer x.val=⊥ := by
  let z : L := ⟨C.flow.eval (x.val,-ν x.val),actual_rank_one_flow_tube_return_to_reference hμ c C x⟩
  apply le_antisymm _ bot_le
  intro g hg
  change ψ.action g x.val=x.val at hg
  have hz : ψ.action g z.val=z.val := by
    change ψ.action g (C.flow.eval (x.val,-ν x.val))=C.flow.eval (x.val,-ν x.val)
    rw [← C.equivariantFlow,hg]
  have h : g∈ψ.stabilizer z.val := hz
  rwa [hFree z] at h

omit [T2Space M] in
include hμ in
theorem actual_rank_one_proper_flow_layer_rank (C : CFlow) (t : Clock(C)) (x : QAt(t.val)) :
    Surjective (show ES→L[ℝ]TD from mfderiv IS Iμ μ x.val) :=
  actual_rank_one_proper_flow_band_original_regularity hμ c C
    ⟨x.val,by
      have hx := (actual_rank_one_original_tube_clock_level c x.val t.val).mpr x.property
      change ν x.val∈Ioo _ _
      rw [hx]
      exact t.property⟩

/-- A fixed-time flow gives a native diffeomorphism on the two
actual original regular-level atlases. Both maps are the literal
forward and reverse complete flow; equality of levels is not assumed. -/
def actualRankOneOriginalFlowLayerDiffeomorph (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val))
      (actual_rank_one_proper_flow_layer_rank hμ c C t)
    Diffeomorph IL IL L (QAt(t.val)) ∞ := by
  let hRank := actual_rank_one_proper_flow_layer_rank hμ c C t
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val)) hRank
  let f (z : L) := C.flow.eval (z.val,t.val)
  let g (x : QAt(t.val)) := C.flow.eval (x.val,-t.val)
  have hf : ∀ z, μ (f z)=level(t.val) := fun z=>
    (actual_rank_one_original_tube_clock_level c (f z) t.val).mp
      (actual_rank_one_flow_tube_eval_clock hμ c C z t)
  have hg : ∀ x, μ (g x)=c := by
    intro x
    have hx := (actual_rank_one_original_tube_clock_level c x.val t.val).mpr x.property
    let y : Band(C) := ⟨x.val,by change ν x.val∈Ioo _ _; rw [hx]; exact t.property⟩
    have h := actual_rank_one_flow_tube_return_to_reference hμ c C y
    change μ (C.flow.eval (x.val,-ν x.val))=c at h
    rw [hx] at h
    exact h
  have hsf : ContMDiff IL IS ∞ f := C.smooth.comp
    ((actual_original_regular_level_inclusion_smooth hμ c hR).prodMk contMDiff_const)
  have hsg : ContMDiff IL IS ∞ g := C.smooth.comp
    ((actual_original_regular_level_inclusion_smooth hμ (level(t.val)) hRank).prodMk contMDiff_const)
  refine ⟨⟨actualNativeFixedLevelLift μ (level(t.val)) f hf,actualNativeFixedLevelLift μ c g hg,?_,?_⟩,
    actual_original_regular_level_smooth_lift hμ (level(t.val)) hRank f hsf hf,
    actual_original_regular_level_smooth_lift hμ c hR g hsg hg⟩
  · intro z
    apply Subtype.ext
    change C.flow.eval (C.flow.eval (z.val,t.val),-t.val)=z.val
    rw [← C.flow.time_add,neg_add_cancel,C.flow.zero]
  · intro x
    apply Subtype.ext
    change C.flow.eval (C.flow.eval (x.val,-t.val),t.val)=x.val
    rw [← C.flow.time_add,add_neg_cancel,C.flow.zero]

theorem actual_rank_one_proper_flow_layer_equivariant (C : CFlow) (t : Clock(C)) (g : G) (z : L) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val))
      (actual_rank_one_proper_flow_layer_rank hμ c C t)
    (actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t) (actualOriginalFreeLevelAction hμ c (g,z)) =
      actualOriginalFreeLevelAction hμ (level(t.val))
        (g,(actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t) z) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val))
    (actual_rank_one_proper_flow_layer_rank hμ c C t)
  exact Subtype.ext (C.equivariantFlow g z.val t.val)

include hR in
/-- Properness is also proved for the genuine restricted clock with
the open clock as its codomain. The actual inverse tube identifies
it with projection off the compact original reference level. -/
theorem actual_rank_one_proper_flow_restricted_clock (C : CFlow) (hP : IsProperMap μ) :
    IsProperMap (fun x : Band(C)=>(⟨ν x.val,x.property⟩:Clock(C))) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  let S := actualOriginalRegularLevelClosedSubmanifold hμ c hR
  let d := actualRankOneOriginalRawFlowTube hμ c hR C
  letI : CompactSpace L := BookNativeRawMomentBand.initial_compact S d
    (actual_rank_one_original_tube_clock_proper c hP)
  have h := (isProperMap_snd_of_compactSpace (X:=L) (Y:=Clock(C))).comp
    d.tube.symm.toHomeomorph.isProperMap
  exact h

/-- A witness to the actual original proper free band, carrying the
constructed invariant field/flow together with the given reference
freeness. Whole-band freeness and all native tube maps follow. -/
structure ActualRankOneOriginalProperFreeFlowTube (hμ : IsMomentMap ψ w μ) (c : TD) where
  complete : ActualTubeStockCompleteFlow ψ (actualRankOneOriginalCenteredClock μ c)
  freeOnOriginalReference : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥

include hR in
theorem exists_actual_rank_one_original_proper_free_flow_tube (hP : IsProperMap μ)
    (hFree : ∀ z : L,ψ.stabilizer z.val=⊥) :
    Nonempty (ActualRankOneOriginalProperFreeFlowTube hμ c) := by
  obtain ⟨C⟩ := exists_actual_rank_one_original_proper_transverse_complete_flow hμ c hR hP
  exact ⟨⟨C,hFree⟩⟩

#print axioms exists_actual_rank_one_original_proper_transverse_complete_flow
#print axioms actual_rank_one_proper_flow_band_unit_transverse
#print axioms actual_rank_one_proper_flow_band_original_regularity
#print axioms actual_rank_one_proper_flow_raw_equivariant
#print axioms actual_rank_one_proper_flow_band_original_free
#print axioms actualRankOneOriginalFlowLayerDiffeomorph
#print axioms actual_rank_one_proper_flow_layer_equivariant
#print axioms actual_rank_one_proper_flow_restricted_clock
#print axioms exists_actual_rank_one_original_proper_free_flow_tube
end CannasHarness.Smooth.Ch30ActualTransverseTube
