import CannasHarness.Chapter28NativeClockSaturatedInverseReadout
import CannasHarness.Chapter23ActualAddCircleAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold

namespace CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28NativeClockSaturatedInverseReadout

local notation "IR" => 𝓘(ℝ,ℝ)

/-- At the real lift of any one phase, use its genuine stock interval
window. This step needs neither a global angle nor a Lie group instance
for addition in the phase parameter. -/
private theorem shiftedShortPhase_smoothAt_zero (τ : ℝ) (hτ : 0<τ) (s : ℝ) :
    letI := actualAddCircleChartedSpace τ hτ
    ContMDiffAt IR IR ∞ (fun t : ℝ => ((s+t : ℝ) : AddCircle τ)) 0 := by
  letI := actualAddCircleChartedSpace τ hτ
  letI := actualAddCircle_isManifold τ hτ
  let w := actualCircleWindow τ hτ (s-τ/2)
  have hws : s ∈ w.symm.target := by
    change s-τ/2 < s ∧ s < s-τ/2+τ
    exact ⟨by linarith,by linarith⟩
  have hW : w.symm ∈ maximalAtlas IR ∞ (AddCircle τ) :=
    IsManifold.subset_maximalAtlas (I:=IR) (n:=∞)
      (actualAddCircleWindow_mem_atlas τ hτ (s-τ/2))
  have hw : ContMDiffAt IR IR ∞ w s := by
    simpa only [OpenPartialHomeomorph.symm_symm] using
      (contMDiffAt_symm_of_mem_maximalAtlas hW hws)
  have hs : ContMDiff IR IR ∞ (fun t : ℝ => s+t) :=
    (contDiff_const.add contDiff_id).contMDiff
  exact hw.comp_of_eq (hs.contMDiffAt (x:=0)) (add_zero s)

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  {τ : ℝ} [AddAction (AddCircle τ) N] {Γ : ℝ × N → N} {r : N} {Y : E}

local notation "IE" => 𝓘(ℝ,E)

/-- The actual full phase homeomorphism has smooth forward map in the
native product with the open transverse disk and the unchanged native
open subset of the original level. -/
theorem nativeClockSaturatedProduct_forward_smooth (hτ : 0<τ)
    (hAct : letI := actualAddCircleChartedSpace τ hτ
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (fun x : AddCircle τ × N => x.1 +ᵥ x.2))
    (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
      (nativeClockTransverseSlice r A.functional) A.radius) :
    letI := actualAddCircleChartedSpace τ hτ
    letI : ChartedSpace A.functional.ker B.diskOpen :=
      TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
    letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
    ContMDiff (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) IE ∞
      (B.homeomorph : AddCircle τ × B.diskOpen → B.imageOpen) := by
  letI := actualAddCircleChartedSpace τ hτ
  let W := A.functional.ker
  let IW := 𝓘(ℝ,W)
  let D := B.diskOpen
  let O := B.imageOpen
  letI : ChartedSpace W D := TopologicalSpace.Opens.instChartedSpace (H:=W) D
  letI : ChartedSpace E O := TopologicalSpace.Opens.instChartedSpace (H:=E) O
  let σ := nativeClockTransverseSlice r A.functional
  let f : AddCircle τ × D → O := B.homeomorph
  have hσ : ContMDiff IW IE ∞ (fun w : D => σ w.1) := by
    have h := (nativeClockTransverseSlice_geometry r A.functional).2.2.1
    exact h.comp_contMDiff (contMDiff_subtype_val (I:=IW) (U:=D))
      (fun w => A.slice_in_chart (Metric.ball_subset_ball B.radius_lt.le w.property))
  have hThen : ContMDiff (ModelWithCorners.prod IR IW) (ModelWithCorners.prod IR IE) ∞
      (fun x : AddCircle τ × D => (x.1,σ x.2.1)) :=
    contMDiff_fst.prodMk (hσ.comp contMDiff_snd)
  change ContMDiff (ModelWithCorners.prod IR IW) IE ∞ f
  apply (ContMDiff.subtypeVal_comp_iff (I:=ModelWithCorners.prod IR IW) (I':=IE) O f).mp
  apply (hAct.comp hThen).congr
  intro x
  exact B.homeomorph_apply x

omit [IsManifold 𝓘(ℝ,E) ∞ N] in
/-- The same topological inverse is intrinsically smooth at every
point: remove a fixed phase, read the exact local short box, and
return its time using a real lift only near that phase. -/
theorem nativeClockSaturatedProduct_inverse_smooth (hτ : 0<τ)
    (hAct : letI := actualAddCircleChartedSpace τ hτ
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (fun x : AddCircle τ × N => x.1 +ᵥ x.2))
    (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
      (nativeClockTransverseSlice r A.functional) A.radius)
    (hRead : ∀ v ∈ A.chart.source, A.chart v =
      (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional v.2) :
    letI := actualAddCircleChartedSpace τ hτ
    letI : ChartedSpace A.functional.ker B.diskOpen :=
      TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
    letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
    ContMDiff IE (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) ∞
      (B.homeomorph.symm : B.imageOpen → AddCircle τ × B.diskOpen) := by
  letI := actualAddCircleChartedSpace τ hτ
  let W := A.functional.ker
  let IW := 𝓘(ℝ,W)
  let IX := 𝓘(ℝ,ℝ × W)
  let D := B.diskOpen
  let O := B.imageOpen
  letI : ChartedSpace W D := TopologicalSpace.Opens.instChartedSpace (H:=W) D
  letI : ChartedSpace E O := TopologicalSpace.Opens.instChartedSpace (H:=E) O
  let e : AddCircle τ × D ≃ₜ O := B.homeomorph
  change ContMDiff IE (ModelWithCorners.prod IR IW) ∞ (e.symm : O → AddCircle τ × D)
  intro y
  let x := e.symm y
  let a := x.1
  let u : O → N := fun z => (-a) +ᵥ (z:N)
  let d : O → ℝ × W := A.chart.symm ∘ u
  obtain ⟨hyT,hyD⟩ := nativeClockSaturatedInverse_center A B hRead y
  have hyT' : u y ∈ A.chart.target := hyT
  have hyD' : d y = (0,x.2.1) := hyD
  have hU : ContMDiff IE IE ∞ u :=
    hAct.comp (contMDiff_const.prodMk (contMDiff_subtype_val (I:=IE) (U:=O)))
  have hd : ContMDiffAt IE IX ∞ d y :=
    (A.inverse_smooth.contMDiffAt (A.chart.open_target.mem_nhds hyT')).comp y hU.contMDiffAt
  have hd₁ : ContMDiffAt IE IR ∞ (fun z : O => (d z).1) y :=
    (ContinuousLinearMap.fst ℝ ℝ W).contDiff.contMDiff.contMDiffAt.comp y hd
  have hd₂ : ContMDiffAt IE IW ∞ (fun z : O => (d z).2) y :=
    (ContinuousLinearMap.snd ℝ ℝ W).contDiff.contMDiff.contMDiffAt.comp y hd
  have hyW : (d y).2 ∈ Metric.ball (0:W) B.radius := by
    rw [hyD']
    exact x.2.2
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective a
  have hs' : (s : AddCircle τ) = a := hs
  have ht0 : (d y).1 = 0 := congrArg Prod.fst hyD'
  let β : O → AddCircle τ := fun z => ((s+(d z).1 : ℝ) : AddCircle τ)
  have hβ : ContMDiffAt IE IR ∞ β y :=
    (shiftedShortPhase_smoothAt_zero τ hτ s).comp_of_eq hd₁ ht0
  have hNearT : ∀ᶠ z in 𝓝 y, u z ∈ A.chart.target :=
    hU.continuous.continuousAt.preimage_mem_nhds (A.chart.open_target.mem_nhds hyT')
  have hNearW : ∀ᶠ z in 𝓝 y, (d z).2 ∈ Metric.ball (0:W) B.radius :=
    hd₂.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hyW)
  have hReadout : ∀ᶠ z in 𝓝 y, (e.symm z).1 = β z ∧ (e.symm z).2.1 = (d z).2 := by
    filter_upwards [hNearT,hNearW] with z hzT hzW
    have hEq : e.symm z = (a + ((d z).1 : AddCircle τ),⟨(d z).2,hzW⟩) :=
      nativeClockSaturatedInverse_translated A B hRead a z hzT hzW
    constructor
    · exact (congrArg Prod.fst hEq).trans (by
        change a + ((d z).1 : AddCircle τ) = ((s+(d z).1 : ℝ) : AddCircle τ)
        rw [AddCircle.coe_add,hs'])
    · exact congrArg (fun b : AddCircle τ × D => b.2.1) hEq
  have h1 : ContMDiffAt IE IR ∞ (fun z : O => (e.symm z).1) y :=
    hβ.congr_of_eventuallyEq (hReadout.mono (fun _ hz => hz.1))
  have h2a : ContMDiffAt IE IW ∞ (Subtype.val ∘ fun z : O => (e.symm z).2) y :=
    hd₂.congr_of_eventuallyEq (hReadout.mono (fun _ hz => hz.2))
  have h2 : ContMDiffAt IE IW ∞ (fun z : O => (e.symm z).2) y :=
    (ContMDiffAt.subtypeVal_comp_iff (I:=IE) (I':=IW) D (fun z : O => (e.symm z).2) y).mp h2a
  exact h1.prodMk h2

/-- This is the verified homeomorphism itself, upgraded to a native
diffeomorphism; both open-subtype carriers are unchanged. -/
def nativeClockSaturatedProduct_diffeomorph (hτ : 0<τ)
    (hAct : letI := actualAddCircleChartedSpace τ hτ
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (fun x : AddCircle τ × N => x.1 +ᵥ x.2))
    (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
      (nativeClockTransverseSlice r A.functional) A.radius)
    (hRead : ∀ v ∈ A.chart.source, A.chart v =
      (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional v.2) :
    letI := actualAddCircleChartedSpace τ hτ
    letI : ChartedSpace A.functional.ker B.diskOpen :=
      TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
    letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
    Diffeomorph (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) IE (AddCircle τ × B.diskOpen) B.imageOpen ∞ := by
  letI := actualAddCircleChartedSpace τ hτ
  letI : ChartedSpace A.functional.ker B.diskOpen :=
    TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
  letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
  exact ⟨B.homeomorph.toEquiv,nativeClockSaturatedProduct_forward_smooth hτ hAct A B,
    nativeClockSaturatedProduct_inverse_smooth hτ hAct A B hRead⟩

#print axioms nativeClockSaturatedProduct_forward_smooth
#print axioms nativeClockSaturatedProduct_inverse_smooth
#print axioms nativeClockSaturatedProduct_diffeomorph
end CannasHarness.Chapter28NativeClockSaturatedDiffeomorph
