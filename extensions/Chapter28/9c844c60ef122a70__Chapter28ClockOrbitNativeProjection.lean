import CannasHarness.Chapter28ClockOrbitNativeAtlas
import CannasHarness.Chapter28NativeClockSaturatedOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitNativeProjection
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart
open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ClockOrbitCommonChart
open CannasHarness.Chapter28ClockOrbitNativeAtlas
open CannasHarness.Chapter28NativeClockSaturatedOverlap

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] {τ : ℝ} [AddAction (AddCircle τ) N]
  {Γ : ℝ × N → N} {Y : N → E}
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,ClockOrbitCommonModel E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (hπ : IsOpenMap (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N))

/-- The preferred common chart pulls back under the actual projection
to precisely the original saturated native product window. -/
theorem clockOrbitDatum_projection_mem_iff {y : (ClockOrbitQuotient (AddCircle τ) N)} (d : ClockOrbitAtlasDatum Γ Y y) (x : N) :
    (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x ∈ (d.chart hπ).source ↔ x ∈ d.full.imageOpen := by
  change (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x ∈ (clockOrbitCommonChart d.full hπ d.modelEquiv).source ↔ x ∈ d.full.imageOpen
  rw [clockOrbitCommonChart_source]
  exact clockOrbitWindow_mem_iff d.full hπ x

/-- In a true local saturated product the actual quotient projection
reads the old transverse coordinate in the fixed common model. -/
theorem clockOrbitDatum_projection_coordinates {y : (ClockOrbitQuotient (AddCircle τ) N)} (d : ClockOrbitAtlasDatum Γ Y y)
    (a : (AddCircle τ)) (w : d.full.diskOpen) :
    d.chart hπ ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (d.full.homeomorph (a,w) : N)) = d.modelEquiv w.1 :=
  congrArg d.modelEquiv (clockOrbitChart_apply_product d.full hπ a w)

/-- This formula uses the true native inverse of the old local
product at the original point, not a supplied smooth local flow. -/
theorem clockOrbitDatum_projection_readout {y : (ClockOrbitQuotient (AddCircle τ) N)} (d : ClockOrbitAtlasDatum Γ Y y) (x : d.full.imageOpen) :
    d.chart hπ ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (x:N)) = d.modelEquiv (d.full.homeomorph.symm x).2.1 := by
  let z := d.full.homeomorph.symm x
  have h : (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (d.full.homeomorph z : N) = (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (x:N) :=
    congrArg (fun b : d.full.imageOpen => (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (b:N)) (d.full.homeomorph.apply_symm_apply x)
  exact (congrArg (d.chart hπ) h.symm).trans (clockOrbitDatum_projection_coordinates hπ d z.1 z.2)

variable (F : ∀ y : (ClockOrbitQuotient (AddCircle τ) N), ClockOrbitAtlasDatum Γ Y y)

/-- Smoothness of the exact original stock quotient projection in
the exact chosen atlas: restrict to the original saturated product
window over the preferred quotient chart, apply the existing native
inverse, take its transverse coordinate and then the fixed linear
model readout. -/
theorem clockOrbitNativeProjection_smooth (hτ : 0<τ)
    (hM : letI := clockOrbitNativeChartedSpace hπ Γ Y F
      IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N))
    (hI : ∀ y : (ClockOrbitQuotient (AddCircle τ) N), clockSaturatedNativeInverseSmooth (E:=E) hτ (F y).full) :
    letI := clockOrbitNativeChartedSpace hπ Γ Y F
    ContMDiff IE IP ∞ (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) := by
  letI := clockOrbitNativeChartedSpace hπ Γ Y F
  letI : IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N) := hM
  letI := actualAddCircleChartedSpace τ hτ
  change ContMDiff IE IP ∞ (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N)
  intro x
  let y := (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x
  let d := F y
  let B := d.full
  let W := d.short.functional.ker
  let IW := 𝓘(ℝ,W)
  let Iprod := ModelWithCorners.prod IR IW
  let O := B.imageOpen
  let D := B.diskOpen
  letI : ChartedSpace E O := TopologicalSpace.Opens.instChartedSpace (H:=E) O
  letI : ChartedSpace W D := TopologicalSpace.Opens.instChartedSpace (H:=W) D
  let c := d.chart hπ
  let g : O → (ClockOrbitQuotient (AddCircle τ) N) := fun u => (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (u:N)
  have hx : x ∈ O := (clockOrbitDatum_projection_mem_iff hπ d x).mp (d.chart_center hπ).1
  have hIs : ContMDiff IE Iprod ∞ (B.homeomorph.symm : O → (AddCircle τ) × D) := hI y
  have hJ : ContMDiff IW IP ∞ d.modelEquiv := d.modelEquiv.contDiff.contMDiff
  have hRead : ContMDiff IE IP ∞ (c ∘ g) :=
    (hJ.comp ((contMDiff_subtype_val (I:=IW) (U:=D)).comp (contMDiff_snd.comp hIs))).congr
      (clockOrbitDatum_projection_readout hπ d)
  have hOn (u : O) : g u ∈ c.source :=
    (clockOrbitDatum_projection_mem_iff hπ d (u:N)).mpr u.2
  have hcI : ContMDiffOn IP IP ∞ c.symm c.target :=
    contMDiffOn_chart_symm (I:=IP) (n:=∞) (x:=y)
  have hg : ContMDiff IE IP ∞ g :=
    (hcI.comp_contMDiff hRead (fun u => c.map_source (hOn u))).congr
      (fun u => (c.left_inv (hOn u)).symm)
  exact (contMDiffAt_subtype_iff (I:=IE) (I':=IP) (U:=O) (f:=(clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N)) (x:=⟨x,hx⟩)).mp hg.contMDiffAt

#print axioms clockOrbitDatum_projection_mem_iff
#print axioms clockOrbitDatum_projection_coordinates
#print axioms clockOrbitDatum_projection_readout
#print axioms clockOrbitNativeProjection_smooth
end CannasHarness.Chapter28ClockOrbitNativeProjection
