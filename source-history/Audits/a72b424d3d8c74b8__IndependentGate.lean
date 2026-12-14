import CannasHarness.Chapter30ActualRankOneOriginalProperFreeFlowTube

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5050000
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30TransverseTubeIndependent
open Ch30ActualFreeOriginalReduction Ch30ActualSliceLevelAtlas Ch30NativeChern
open Ch30ActualTransverseTube CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local instance stockCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IE" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,EL)
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,
    Surjective (show RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val))
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "hν" => actual_rank_one_original_tube_clock_smooth hμ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C : CFlow)))
local notation:max "Band(" C ")" => bookNativeActualMomentBand ν (ContMDiff.continuous hν) (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C : CFlow)))

/-- Only actual original moment, properness, and free/regular reference
are inputs; no vector field, flow, radius, metric, or comparison. -/
theorem literal_original_free_regular_flow_band (hP : IsProperMap μ)
    (hFree : ∀ z : L,ψ.stabilizer z.val=⊥) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ∃ C : CFlow,
      ∃ B : BookNativeRawMomentBand (E:=ES) (F:=EL) ν (hν).continuous C.bump.rIn (Subtype.val:L→M),
        (∀ x : Band(C),(show ES→L[ℝ]ℝ from mfderiv IE 𝓘(ℝ,ℝ) ν x.val) (show ES from C.field.atPoint x.val)=(1:ℝ)) ∧
        (∀ x : Band(C),ψ.stabilizer x.val=⊥) ∧
        IsProperMap (fun x : Band(C)=>(⟨ν x.val,x.property⟩:Clock(C))) ∧
        (∀ (g : G) (z : L) (t : Clock(C)),
          B.map (actualOriginalFreeLevelAction hμ c (g,z),t)=ψ.action g (B.map (z,t))) ∧
        (∀ t : Clock(C),range (B.slice t)=μ⁻¹'{(actualRankOneOriginalCenteredDual c).symm t.val}) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  obtain ⟨Z⟩ := exists_actual_rank_one_original_proper_free_flow_tube hμ c hR hP hFree
  let C := Z.complete
  refine ⟨C,actualRankOneOriginalRawFlowTube hμ c hR C,
    actual_rank_one_proper_flow_band_unit_transverse hμ c C,
    actual_rank_one_proper_flow_band_original_free hμ c C Z.freeOnOriginalReference,
    actual_rank_one_proper_flow_restricted_clock hμ c hR C hP,
    actual_rank_one_proper_flow_raw_equivariant hμ c hR C,
    actual_rank_one_raw_flow_tube_original_level hμ c hR C⟩

/-- The maps on any specific nearby literal level use exactly the two
distinct original native level atlases, with genuine inverse and
phase action on both sides. -/
theorem literal_original_flow_layer_maps (C : CFlow) (t : Clock(C)) :
    let η := (actualRankOneOriginalCenteredDual c).symm t.val
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ η (actual_rank_one_proper_flow_layer_rank hμ c C t)
    ∃ Ψ : Diffeomorph IF IF L (ActualNativeFixedLevel μ η) ∞,
      (∀ z,(Ψ z).val=C.flow.eval (z.val,t.val)) ∧
      (∀ x,(Ψ.symm x).val=C.flow.eval (x.val,-t.val)) ∧
      (∀ (g : G) (z : L),Ψ (actualOriginalFreeLevelAction hμ c (g,z))=
        actualOriginalFreeLevelAction hμ η (g,Ψ z)) := by
  let η := (actualRankOneOriginalCenteredDual c).symm t.val
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ η (actual_rank_one_proper_flow_layer_rank hμ c C t)
  exact ⟨actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t,
    fun _=>rfl,fun _=>rfl,actual_rank_one_proper_flow_layer_equivariant hμ c hR C t⟩

#print axioms literal_original_free_regular_flow_band
#print axioms literal_original_flow_layer_maps
end CannasHarness.Smooth.Ch30TransverseTubeIndependent
