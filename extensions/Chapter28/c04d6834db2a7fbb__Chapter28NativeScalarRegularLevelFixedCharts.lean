import CannasHarness.Chapter28NativeScalarRegularLevelModels
import CannasHarness.Chapter28NativeScalarHeightLevelOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelOverlap
open CannasHarness.Chapter28NativeScalarRegularLevelModels

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (modelWithCornersSelf ℝ E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
/-- At each actual point use the verified native open IFT chart
of the original height, supplied by actual scalar surjectivity. -/
def nativeScalarHeightFixedLevelAmbientChart (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) : NativeScalarHeightLocalChart (E:=E) h (q:N) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Classical.choice (exists_nativeScalarHeightLocalChart (E:=E) h hH (q:N) (hR q))

def nativeScalarHeightFixedLevelSlice (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) : NativeScalarHeightLevelSlice (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q) :=
  Classical.choice (exists_nativeScalarHeightLevelSlice (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q))

/-- Same literal inherited level throughout. Move from its description
at the fixed base height to the very same individual points of the
center-height slice, then postcompose the rank-derived linear model. -/
def nativeScalarHeightFixedLevelChart (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) : OpenPartialHomeomorph (nativeScalarHeightLevel h p) (NativeScalarHeightKernel (E:=E) h p) :=
  ((nativeScalarHeightLevelSameWindow (h:=h) (p₁:=p) (p₂:=(q:N)) q.property.symm).trans
    (nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).chart).transHomeomorph (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q).toHomeomorph

theorem nativeScalarHeightFixedLevelChart_source (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q : nativeScalarHeightLevel h p) :
    (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q).source = (Subtype.val : nativeScalarHeightLevel h p → N) ⁻¹'
      (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q).chart.source := by
  unfold nativeScalarHeightFixedLevelChart
  rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
    (nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).source_eq]
  change univ ∩ ((Subtype.val : nativeScalarHeightLevel h p → N) ⁻¹' (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q).chart.source) = _
  exact univ_inter _

theorem nativeScalarHeightFixedLevelChart_target (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q : nativeScalarHeightLevel h p) :
    (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q).target = (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q).symm ⁻¹' (nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).chart.target := by
  unfold nativeScalarHeightFixedLevelChart
  rw [OpenPartialHomeomorph.transHomeomorph_target,OpenPartialHomeomorph.trans_target]
  change (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q).symm ⁻¹' ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).chart.target ∩
    (nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).chart.symm ⁻¹' univ) = _
  simp only [preimage_univ,inter_univ]

theorem nativeScalarHeightFixedLevelChart_forward (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q r : nativeScalarHeightLevel h p) :
    nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q r = nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q).chart (r:N)).2 :=
  congrArg (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).forward_readout _)

theorem nativeScalarHeightFixedLevelChart_inverse_point (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) (v : NativeScalarHeightKernel (E:=E) h p) :
    ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q).symm v : N) =
      ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q).chart.symm ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q).symm v) : N) := rfl

theorem nativeScalarHeightFixedLevelChart_center (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q : nativeScalarHeightLevel h p) :
    q ∈ (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q).source ∧ nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q q = 0 := by
  constructor
  · rw [nativeScalarHeightFixedLevelChart_source]
    exact (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q).center_mem
  · rw [nativeScalarHeightFixedLevelChart_forward,(nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q).center_zero]
    exact (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q).map_zero

/-- The actual literal level, with its subtype topology, acquires a
single model equal to the actual kernel at the given base point. -/
@[reducible] def nativeScalarHeightFixedLevelChartedSpace (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) :
    ChartedSpace (NativeScalarHeightKernel (E:=E) h p) (nativeScalarHeightLevel h p) where
  atlas := Set.range (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR)
  chartAt := nativeScalarHeightFixedLevelChart (E:=E) h p hH hR
  mem_chart_source q := (nativeScalarHeightFixedLevelChart_center (E:=E) h p hH hR q).1
  chart_mem_atlas q := mem_range_self q

#print axioms nativeScalarHeightFixedLevelAmbientChart
#print axioms nativeScalarHeightFixedLevelSlice
#print axioms nativeScalarHeightFixedLevelChart_source
#print axioms nativeScalarHeightFixedLevelChart_target
#print axioms nativeScalarHeightFixedLevelChart_inverse_point
#print axioms nativeScalarHeightFixedLevelChart_center
#print axioms nativeScalarHeightFixedLevelChartedSpace
end CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
