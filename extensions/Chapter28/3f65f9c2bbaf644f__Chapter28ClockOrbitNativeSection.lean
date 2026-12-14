import CannasHarness.Chapter28ClockOrbitNativeProjection
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitNativeSection
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart
open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ClockOrbitCommonChart
open CannasHarness.Chapter28ClockOrbitNativeAtlas
open CannasHarness.Chapter28ClockOrbitNativeProjection

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] {τ : ℝ} [AddAction (AddCircle τ) N]
  {Γ : ℝ × N → N} {Y : N → E}
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,ClockOrbitCommonModel E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (hπ : IsOpenMap (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N))
variable {y : (ClockOrbitQuotient (AddCircle τ) N)} (d : ClockOrbitAtlasDatum Γ Y y)

/-- The actual section on the preferred quotient chart is the
original transverse section, optionally translated by one fixed real
period class. Outside the chart no section property is asserted. -/
def clockOrbitDatum_section (a : (AddCircle τ)) (v : (ClockOrbitQuotient (AddCircle τ) N)) : N :=
  a +ᵥ nativeClockTransverseSlice d.base d.short.functional (d.modelEquiv.symm (d.chart hπ v))

theorem clockOrbitDatum_section_disk (v : (ClockOrbitQuotient (AddCircle τ) N)) (hv : v ∈ (d.chart hπ).source) :
    d.modelEquiv.symm (d.chart hπ v) ∈ d.full.diskOpen := by
  have h : d.chart hπ v ∈ (d.chart hπ).target := (d.chart hπ).map_source hv
  have ht : (d.chart hπ).target = d.modelEquiv.symm ⁻¹' (d.full.diskOpen : Set d.short.functional.ker) :=
    clockOrbitCommonChart_target d.full hπ d.modelEquiv
  have hw : d.chart hπ v ∈ d.modelEquiv.symm ⁻¹' (d.full.diskOpen : Set d.short.functional.ker) :=
    ht ▸ h
  exact hw

theorem clockOrbitDatum_section_rightInvOn (a : (AddCircle τ)) :
    EqOn ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) ∘ clockOrbitDatum_section hπ d a) id (d.chart hπ).source := by
  intro v hv
  let σ := nativeClockTransverseSlice d.base d.short.functional
  let w : d.full.diskOpen := ⟨d.modelEquiv.symm (d.chart hπ v),clockOrbitDatum_section_disk hπ d v hv⟩
  have hi : (d.chart hπ).symm (d.chart hπ v) = (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (σ w.1) :=
    clockOrbitChart_symm_apply d.full hπ w
  change (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (a +ᵥ σ w.1) = v
  exact (clockOrbitProjection_vadd a (σ w.1)).trans (hi.symm.trans ((d.chart hπ).left_inv hv))

/-- The fixed phase can be chosen to lift the actual point in its
old saturated product, not just a representative on the disk. -/
theorem clockOrbitDatum_section_through_product (a : (AddCircle τ)) (w : d.full.diskOpen) :
    clockOrbitDatum_section hπ d a ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (d.full.homeomorph (a,w) : N)) =
      (d.full.homeomorph (a,w) : N) := by
  let σ := nativeClockTransverseSlice d.base d.short.functional
  have hw : d.modelEquiv.symm (d.chart hπ ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (d.full.homeomorph (a,w) : N))) = w.1 :=
    (congrArg d.modelEquiv.symm (clockOrbitDatum_projection_coordinates hπ d a w)).trans
      (d.modelEquiv.symm_apply_apply w.1)
  exact (congrArg (fun x : d.short.functional.ker => a +ᵥ σ x) hw).trans
    (d.full.homeomorph_apply (a,w)).symm

variable [IsManifold 𝓘(ℝ,E) ∞ N]
variable (F : ∀ y : (ClockOrbitQuotient (AddCircle τ) N), ClockOrbitAtlasDatum Γ Y y)

/-- The original (possibly fixed-phase-translated) section is
smooth on the entire true common-model chart source. -/
theorem clockOrbitNativeSection_smoothOn (hτ : 0<τ)
    (hM : letI := clockOrbitNativeChartedSpace hπ Γ Y F
      IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N))
    (hAct : letI := actualAddCircleChartedSpace τ hτ
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (fun x : (AddCircle τ) × N => x.1 +ᵥ x.2))
    (y : (ClockOrbitQuotient (AddCircle τ) N)) (a : (AddCircle τ)) :
    letI := clockOrbitNativeChartedSpace hπ Γ Y F
    ContMDiffOn IP IE ∞ (clockOrbitDatum_section hπ (F y) a) ((F y).chart hπ).source := by
  letI := clockOrbitNativeChartedSpace hπ Γ Y F
  letI : IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N) := hM
  letI := actualAddCircleChartedSpace τ hτ
  let d := F y
  let W := d.short.functional.ker
  let IW := 𝓘(ℝ,W)
  let c := d.chart hπ
  let σ := nativeClockTransverseSlice d.base d.short.functional
  let f : (ClockOrbitQuotient (AddCircle τ) N) → W := d.modelEquiv.symm ∘ c
  have hc : ContMDiffOn IP IP ∞ c c.source :=
    contMDiffOn_chart (I:=IP) (n:=∞) (x:=y)
  have hJ : ContMDiff IP IW ∞ d.modelEquiv.symm := d.modelEquiv.symm.contDiff.contMDiff
  have hf : ContMDiffOn IP IW ∞ f c.source := hJ.comp_contMDiffOn hc
  have hs := (nativeClockTransverseSlice_geometry d.base d.short.functional).2.2.1
  have hσ : ContMDiffOn IP IE ∞ (σ ∘ f) c.source :=
    hs.comp hf (fun v hv => d.short.slice_in_chart
      (Metric.ball_subset_ball d.full.radius_lt.le (clockOrbitDatum_section_disk hπ d v hv)))
  have ha : ContMDiff IE IE ∞ (fun u : N => a +ᵥ u) :=
    hAct.comp (contMDiff_const.prodMk contMDiff_id)
  exact ha.comp_contMDiffOn hσ

/-- Through every original point the actual projection has a smooth
genuine local right inverse, and its intrinsic derivative composes
with that of the same section to the identity. -/
theorem clockOrbitNativeProjection_section_split (hτ : 0<τ)
    (hM : letI := clockOrbitNativeChartedSpace hπ Γ Y F
      IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N))
    (hAct : letI := actualAddCircleChartedSpace τ hτ
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (fun x : (AddCircle τ) × N => x.1 +ᵥ x.2))
    (hP : letI := clockOrbitNativeChartedSpace hπ Γ Y F
      ContMDiff IE IP ∞ (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N)) (x : N) :
    letI := clockOrbitNativeChartedSpace hπ Γ Y F
    let y := (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x
    let c := (F y).chart hπ
    ∃ s : (ClockOrbitQuotient (AddCircle τ) N) → N,
      ContMDiffOn IP IE ∞ s c.source ∧ s y = x ∧ EqOn ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) ∘ s) id c.source ∧
      (mfderiv IE IP (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x).comp (mfderiv IP IE s y) = ContinuousLinearMap.id ℝ (ClockOrbitCommonModel E) := by
  letI := clockOrbitNativeChartedSpace hπ Γ Y F
  letI : IsManifold IP ∞ (ClockOrbitQuotient (AddCircle τ) N) := hM
  let y := (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x
  let d := F y
  let c := d.chart hπ
  have hy : y ∈ c.source := (d.chart_center hπ).1
  have hx : x ∈ d.full.imageOpen := (clockOrbitDatum_projection_mem_iff hπ d x).mp hy
  let u : d.full.imageOpen := ⟨x,hx⟩
  let b := d.full.homeomorph.symm u
  let s := clockOrbitDatum_section hπ d b.1
  have hE : (d.full.homeomorph b : N) = x :=
    congrArg Subtype.val (d.full.homeomorph.apply_symm_apply u)
  have hS : s y = x :=
    (congrArg s (congrArg (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) hE.symm)).trans
      ((clockOrbitDatum_section_through_product hπ d b.1 b.2).trans hE)
  have hR : EqOn ((clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) ∘ s) id c.source := clockOrbitDatum_section_rightInvOn hπ d b.1
  have hs : ContMDiffOn IP IE ∞ s c.source :=
    clockOrbitNativeSection_smoothOn hπ F hτ hM hAct y b.1
  refine ⟨s,hs,hS,hR,?_⟩
  have hp : ContMDiff IE IP ∞ (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) := hP
  have hDs : HasMFDerivAt IP IE s y (mfderiv IP IE s y) :=
    ((hs.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  let Dπ : E →L[ℝ] (ClockOrbitCommonModel E) := mfderiv IE IP (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) x
  have hDπ : HasMFDerivAt IE IP (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) (s y) Dπ := by
    rw [hS]
    exact (hp.mdifferentiableAt (by simp)).hasMFDerivAt
  have hEq : (clockOrbitProjection (AddCircle τ) : N → ClockOrbitQuotient (AddCircle τ) N) ∘ s =ᶠ[𝓝 y] (id : (ClockOrbitQuotient (AddCircle τ) N) → (ClockOrbitQuotient (AddCircle τ) N)) := by
    filter_upwards [c.open_source.mem_nhds hy] with v hv
    exact hR hv
  exact (hDπ.comp y hDs).mfderiv.symm.trans ((hasMFDerivAt_id (I:=IP) y).congr_of_eventuallyEq hEq).mfderiv

#print axioms clockOrbitDatum_section_rightInvOn
#print axioms clockOrbitDatum_section_through_product
#print axioms clockOrbitNativeSection_smoothOn
#print axioms clockOrbitNativeProjection_section_split
end CannasHarness.Chapter28ClockOrbitNativeSection
