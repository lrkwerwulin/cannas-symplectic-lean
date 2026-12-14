import CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas

/-! The original fixed-level atlas is genuinely compatible with the native
cotangent inclusion and the smooth maps that actually land in the fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 105000

noncomputable section
open Set Function IsManifold
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedSmoothInclusion

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3NativeFixedCoadjointLevel Chapter24ActualSO3NativeFixedRegularChart
  Chapter24ActualSO3NativeFixedLevelAtlas

variable {x : Position}
local notation "IP" => (𝓘(ℝ,Position))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))

local instance kernelNormedGroup (p : ActualSO3NativeFixedLevel x) :
    NormedAddCommGroup (ActualSO3NativeFixedKer p) :=
  Submodule.normedAddCommGroup
    (Chapter24ActualSO3AngularVectorRegular.actualAngularAxialDifferential p.val).ker
local instance kernelNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedKer p) :=
  Submodule.normedSpace
    (Chapter24ActualSO3AngularVectorRegular.actualAngularAxialDifferential p.val).ker
local instance normalNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedNormalModel p) := Prod.normedSpace

/-- The genuine original fixed angular fiber includes smoothly in the
actual native cotangent bundle, in the independently constructed charts. -/
theorem actualSO3NativeFixedSubtypeVal_smooth (hx : x ≠ 0) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    ContMDiff IP IC ∞ (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualSO3NativeFixedLevel_isManifold hx
  intro p
  let B := actualSO3NativeFixedNormalAt hx p
  let C := actualSO3NativeFixedChart B
  let K := 𝓘(ℝ,ActualSO3NativeFixedKer p)
  let L := (actualSO3NativeFixedChartModelEquiv hx p).symm
  have hp : p ∈ C.source := mem_chart_source Position p
  have hM : C ∈ maximalAtlas IP ∞ (ActualSO3NativeFixedLevel x) := by
    change chartAt Position p ∈ _
    exact chart_mem_maximalAtlas p
  have hC : ContMDiffAt IP IP ∞ C p := contMDiffAt_of_mem_maximalAtlas hM hp
  have hL₀ : ContDiff ℝ ∞ (L : Position → ActualSO3NativeFixedKer p) := L.contDiff
  have hL : ContMDiffOn IP K ∞ (L : Position → ActualSO3NativeFixedKer p) C.target :=
    hL₀.contDiffOn.contMDiffOn
  have hMap : MapsTo L C.target (actualSO3NativeFixedSliceWindow B) := by
    intro w hw
    change w ∈ (actualSO3NativeFixedChart B).target at hw
    rwa [actualSO3NativeFixedChart_target] at hw
  have hSlice : ContMDiffOn K IW ∞ (actualSO3NativeFixedSliceCoordinates B)
      (actualSO3NativeFixedSliceWindow B) :=
    (actualSO3NativeFixedSliceCoordinates_smooth B).contMDiffOn
  let F := cotPack ∘ (actualSO3NativeFixedSliceCoordinates B ∘ L)
  have hF : ContMDiffOn IP IC ∞ F C.target :=
    cotPack_smooth.comp_contMDiffOn (hSlice.comp hL hMap)
  have hAt : ContMDiffAt IP IC ∞ F (C p) :=
    hF.contMDiffAt (C.open_target.mem_nhds (C.map_source hp))
  apply (hAt.comp p hC).congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hp] with y hy
  exact (congrArg Subtype.val (C.left_inv hy)).symm.trans
    (actualSO3NativeFixedChart_symm_value B (C y) (C.map_source hy))

/-- Smooth maps into the original fixed fiber are recognized by the genuine
ambient cotangent value, using the exact first-zero normal atlas rather
than a shifted quotient structure. -/
theorem actualSO3NativeFixed_contMDiff_of_subtype (hx : x ≠ 0)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (f : M → ActualSO3NativeFixedLevel x)
    (hf : ContMDiff I IC ∞ (Subtype.val ∘ f)) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    ContMDiff I IP ∞ f := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualSO3NativeFixedLevel_isManifold hx
  intro a
  let p := f a
  let B := actualSO3NativeFixedNormalAt hx p
  let C := actualSO3NativeFixedChart B
  let L := actualSO3NativeFixedChartModelEquiv hx p
  let T : NativeCotangent → Position := fun q => L (B.chart (cotCoords q)).2
  have hB : ContDiff ℝ ∞ (B.chart : W → ActualSO3NativeFixedNormalModel p) := by
    rw [B.formula]
    exact actualSO3NativeFixedNormalCoordinates_smooth hx p
  have hLW : ContDiff ℝ ∞ (fun w : W => L (B.chart w).2) := L.contDiff.comp hB.snd
  have hW : ContMDiff IW IP ∞ (fun w : W => L (B.chart w).2) := hLW.contMDiff
  have hT : ContMDiff IC IP ∞ T := hW.comp cotCoords_smooth
  have hF : ContMDiff I IP ∞ (C ∘ f) := hT.comp hf
  have hp : p ∈ C.source := mem_chart_source Position p
  have hM : C ∈ maximalAtlas IP ∞ (ActualSO3NativeFixedLevel x) := by
    change chartAt Position p ∈ _
    exact chart_mem_maximalAtlas p
  have hC : ContMDiffAt IP IP ∞ C.symm (C p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hM).contMDiffAt
      (C.open_target.mem_nhds (C.map_source hp))
  have hOpen : IsOpen ((cotCoords ∘ Subtype.val ∘ f) ⁻¹' B.chart.source) :=
    B.chart.open_source.preimage (cotCoords_smooth.continuous.comp hf.continuous)
  have ha : a ∈ ((cotCoords ∘ Subtype.val ∘ f) ⁻¹' B.chart.source) := B.center_source
  apply (hC.comp a (hF a)).congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds ha] with y hy
  have hy' : f y ∈ C.source := by
    change f y ∈ (actualSO3NativeFixedChart B).source
    rw [actualSO3NativeFixedChart_source]
    exact hy
  exact (C.left_inv hy').symm

#print axioms actualSO3NativeFixedSubtypeVal_smooth
#print axioms actualSO3NativeFixed_contMDiff_of_subtype

end CannasHarness.Chapter24ActualSO3NativeFixedSmoothInclusion
