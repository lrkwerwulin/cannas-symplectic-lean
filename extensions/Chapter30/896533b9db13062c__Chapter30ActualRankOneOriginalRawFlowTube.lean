import CannasHarness.Chapter30ActualRankOneOriginalProperClock
import CannasHarness.Chapter30ActualNativeRawMomentBand

/-! The actual positive and negative native trajectories give inverse
smooth maps between the literal original reference level times an open
clock and the whole literal original open band. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function Topology TopologicalSpace Manifold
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
local instance actualTubeForwardStockCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,EL×ℝ)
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

omit [T2Space M] in
include hμ in
theorem actual_rank_one_flow_tube_eval_clock (C : CFlow) (z : L) (t : Clock(C)) :
    ν (C.flow.eval (z.val,t.val))=t.val := by
  have hz : ν z.val=0 := (actual_rank_one_original_tube_clock_zero c z.val).mpr z.property
  have h0 : ν z.val∈Ioo (-C.bump.rIn) C.bump.rIn := by
    rw [hz]
    exact ⟨by linarith [C.bump.rIn_pos],C.bump.rIn_pos⟩
  have ht : ν z.val+t.val∈Ioo (-C.bump.rIn) C.bump.rIn := by rw [hz,zero_add]; exact t.property
  rw [actual_tube_complete_flow_clock_translation C.field C.flow ν hν C.bump C.scalarODE
    z.val t.val h0 ht,hz,zero_add]

omit [T2Space M] in
include hμ in
theorem actual_rank_one_flow_tube_return_to_reference (C : CFlow) (x : Band(C)) :
    μ (C.flow.eval (x.val,-ν x.val))=c := by
  apply (actual_rank_one_original_tube_clock_zero c _).mp
  have ht : ν x.val + -ν x.val ∈ Ioo (-C.bump.rIn) C.bump.rIn := by
    rw [add_neg_cancel]
    exact ⟨by linarith [C.bump.rIn_pos],C.bump.rIn_pos⟩
  rw [actual_tube_complete_flow_clock_translation C.field C.flow ν hν C.bump C.scalarODE
    x.val (-ν x.val) x.property ht,add_neg_cancel]

/-- The exact original unsigned transverse tube. Both maps are
actual evaluations of the same constructed ambient complete flow. -/
def actualRankOneOriginalRawFlowTube (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    BookNativeRawMomentBand (E:=ES) (F:=EL) ν (hν).continuous C.bump.rIn (Subtype.val:L→M) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  let φ : L×Clock(C)→M := fun p=>C.flow.eval (p.1.val,p.2.val)
  let k : Band(C)→M := fun x=>C.flow.eval (x.val,-ν x.val)
  have hsφ : ContMDiff IJ IS ∞ φ := by
    rw [modelWithCornersSelf_prod]
    exact C.smooth.comp (((actual_original_regular_level_inclusion_smooth hμ c hR).comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp contMDiff_snd))
  have hsk : ContMDiff IS IS ∞ k := by
    have hx : ContMDiff IS IS ∞ (Subtype.val : Band(C)→M) := contMDiff_subtype_val
    have ht : ContMDiff IS IR ∞ (fun x : Band(C)=> -ν x.val) := ((contDiff_neg).contMDiff.comp ((hν).comp hx))
    exact C.smooth.comp (hx.prodMk ht)
  let f : L×Clock(C)→Band(C) :=
    fun p=>⟨φ p,by change ν (φ p)∈Ioo _ _; rw [actual_rank_one_flow_tube_eval_clock hμ c C p.1 p.2]; exact p.2.property⟩
  let j : Band(C)→L := actualNativeFixedLevelLift μ c k
    (fun x=>actual_rank_one_flow_tube_return_to_reference hμ c C x)
  let s : Band(C)→Clock(C) := fun x=>⟨ν x.val,x.property⟩
  have hf : ContMDiff IJ IS ∞ f := (ContMDiff.subtypeVal_comp_iff _ _).mp hsφ
  have hj : ContMDiff IS IL ∞ j :=
    actual_native_fixed_level_smooth_lift μ hμ.smooth c hR
      (actual_native_fixed_level_standard_finrank μ c hR) k hsk _
  have hs : ContMDiff IS IR ∞ s :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp ((hν).comp contMDiff_subtype_val)
  have hi : ContMDiff IS IJ ∞ (fun x : Band(C)=>(j x,s x)) := by
    rw [modelWithCornersSelf_prod]
    exact hj.prodMk hs
  refine ⟨C.bump.rIn_pos,⟨⟨f,fun x=>(j x,s x),?_ ,?_⟩,hf,hi⟩,?_,?_⟩
  · intro p
    have hp := actual_rank_one_flow_tube_eval_clock hμ c C p.1 p.2
    apply Prod.ext
    · apply Subtype.ext
      change C.flow.eval (C.flow.eval (p.1.val,p.2.val),-ν (C.flow.eval (p.1.val,p.2.val)))=p.1.val
      rw [hp,← C.flow.time_add,neg_add_cancel,C.flow.zero]
    · exact Subtype.ext hp
  · intro x
    apply Subtype.ext
    change C.flow.eval (C.flow.eval (x.val,-ν x.val),ν x.val)=x.val
    rw [← C.flow.time_add,add_neg_cancel,C.flow.zero]
  · intro p
    exact actual_rank_one_flow_tube_eval_clock hμ c C p.1 p.2
  · intro z
    exact C.flow.zero z.val

theorem actual_rank_one_raw_flow_tube_value (C : CFlow) (z : L) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    (actualRankOneOriginalRawFlowTube hμ c hR C).map (z,t)=C.flow.eval (z.val,t.val) := rfl

theorem actual_rank_one_raw_flow_tube_inverse (C : CFlow) (x : Band(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    let p := (actualRankOneOriginalRawFlowTube hμ c hR C).tube.symm x
    p.1.val=C.flow.eval (x.val,-ν x.val) ∧ p.2.val=ν x.val := ⟨rfl,rfl⟩

/-- Every exact clock corresponds to the literal entire original dual
moment level, not just to one point or the image of a coordinate patch. -/
theorem actual_rank_one_raw_flow_tube_original_level (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    range ((actualRankOneOriginalRawFlowTube hμ c hR C).slice t)=
      μ ⁻¹' {(actualRankOneOriginalCenteredDual c).symm t.val} := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  rw [(actualRankOneOriginalRawFlowTube hμ c hR C).slice_range]
  ext x
  exact actual_rank_one_original_tube_clock_level c x t.val

#print axioms actual_rank_one_flow_tube_eval_clock
#print axioms actual_rank_one_flow_tube_return_to_reference
#print axioms actualRankOneOriginalRawFlowTube
#print axioms actual_rank_one_raw_flow_tube_value
#print axioms actual_rank_one_raw_flow_tube_inverse
#print axioms actual_rank_one_raw_flow_tube_original_level
end CannasHarness.Smooth.Ch30ActualTransverseTube
