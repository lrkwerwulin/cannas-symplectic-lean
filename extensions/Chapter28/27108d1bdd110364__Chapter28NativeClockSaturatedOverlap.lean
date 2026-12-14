import CannasHarness.Chapter28CompactClockSaturatedOverlap
import CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeClockSaturatedOverlap
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28CompactClockSaturatedOverlap

variable {E W₁ W₂ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [TopologicalSpace N] [ChartedSpace E N] {τ : ℝ} [AddAction (AddCircle τ) N]
  {r₁ r₂ : N} {σ₁ : W₁ → N} {σ₂ : W₂ → N} {ε₁ ε₂ : ℝ}

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,W₁)
local notation "I₂" => 𝓘(ℝ,W₂)

/-- Native regularity of the exact existing forward map; all
subtypes carry restricted charts, not transported replacement charts. -/
abbrev clockSaturatedNativeForwardSmooth (hτ : 0<τ)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r₁ σ₁ ε₁) : Prop :=
  letI := actualAddCircleChartedSpace τ hτ
  letI : ChartedSpace W₁ B.diskOpen := TopologicalSpace.Opens.instChartedSpace (H:=W₁) B.diskOpen
  letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
  ContMDiff (ModelWithCorners.prod IR I₁) IE ∞ (B.homeomorph : AddCircle τ × B.diskOpen → B.imageOpen)

/-- Native regularity of the exact existing inverse map on its
original saturated image. -/
abbrev clockSaturatedNativeInverseSmooth (hτ : 0<τ)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r₁ σ₁ ε₁) : Prop :=
  letI := actualAddCircleChartedSpace τ hτ
  letI : ChartedSpace W₁ B.diskOpen := TopologicalSpace.Opens.instChartedSpace (H:=W₁) B.diskOpen
  letI : ChartedSpace E B.imageOpen := TopologicalSpace.Opens.instChartedSpace (H:=E) B.imageOpen
  ContMDiff IE (ModelWithCorners.prod IR I₁) ∞
    (B.homeomorph.symm : B.imageOpen → AddCircle τ × B.diskOpen)

/-- Both components of the full original overlap are native smooth.
This is proved by composing the two actual original product charts
on their true common domain, not by assuming smooth additive group
operations in the phase atlas. The phase and transverse maps are
then the literal zero-phase restrictions. -/
theorem clockSaturatedOverlap_nativeSmooth (hτ : 0<τ)
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁ σ₁ ε₁)
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂ σ₂ ε₂)
    (hF : clockSaturatedNativeForwardSmooth (E:=E) hτ B₁)
    (hI : clockSaturatedNativeInverseSmooth (E:=E) hτ B₂) :
    letI := actualAddCircleChartedSpace τ hτ
    let U := clockSaturatedOverlapDisk B₁ B₂
    let V := clockSaturatedOverlapDisk B₂ B₁
    letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
    letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
    ContMDiff (ModelWithCorners.prod IR I₁) (ModelWithCorners.prod IR I₂) ∞
        (clockSaturatedOverlap_coordinates B₁ B₂) ∧
      ContMDiff I₁ IR ∞ (clockSaturatedOverlap_phase B₁ B₂) ∧
      ContMDiff I₁ I₂ ∞ (clockSaturatedOverlap_transverse B₁ B₂) := by
  letI := actualAddCircleChartedSpace τ hτ
  let U := clockSaturatedOverlapDisk B₁ B₂
  let V := clockSaturatedOverlapDisk B₂ B₁
  let D₁ := B₁.diskOpen
  let D₂ := B₂.diskOpen
  let O₁ := B₁.imageOpen
  let O₂ := B₂.imageOpen
  letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
  letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
  letI : ChartedSpace W₁ D₁ := TopologicalSpace.Opens.instChartedSpace (H:=W₁) D₁
  letI : ChartedSpace W₂ D₂ := TopologicalSpace.Opens.instChartedSpace (H:=W₂) D₂
  letI : ChartedSpace E O₁ := TopologicalSpace.Opens.instChartedSpace (H:=E) O₁
  letI : ChartedSpace E O₂ := TopologicalSpace.Opens.instChartedSpace (H:=E) O₂
  let IP₁ := ModelWithCorners.prod IR I₁
  let IP₂ := ModelWithCorners.prod IR I₂
  let v₁ : AddCircle τ × U → AddCircle τ × D₁ :=
    fun x => (x.1,clockSaturatedOverlap_diskInclusion B₁ B₂ x.2)
  let g : AddCircle τ × U → O₂ := fun x => clockSaturatedOverlap_point B₁ B₂ x.1 x.2
  let q : AddCircle τ × U → AddCircle τ × D₂ := B₂.homeomorph.symm ∘ g
  let c : AddCircle τ × U → AddCircle τ × V := clockSaturatedOverlap_coordinates B₁ B₂
  have hi : ContMDiff I₁ I₁ ∞ (clockSaturatedOverlap_diskInclusion B₁ B₂) :=
    contMDiff_inclusion (I:=I₁) (show U ≤ D₁ from fun _ hx => hx.1)
  have hv : ContMDiff IP₁ IP₁ ∞ v₁ := contMDiff_fst.prodMk (hi.comp contMDiff_snd)
  have hf : ContMDiff IP₁ IE ∞ (B₁.homeomorph : AddCircle τ × D₁ → O₁) := hF
  have hInv : ContMDiff IE IP₂ ∞ (B₂.homeomorph.symm : O₂ → AddCircle τ × D₂) := hI
  have hg : ContMDiff IP₁ IE ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff (I:=IP₁) (I':=IE) O₂ g).mp
    exact (contMDiff_subtype_val (I:=IE) (U:=O₁)).comp (hf.comp hv)
  have hq : ContMDiff IP₁ IP₂ ∞ q := hInv.comp hg
  have hEq (x : AddCircle τ × U) :
      q x = ((c x).1,clockSaturatedOverlap_diskInclusion B₂ B₁ (c x).2) :=
    clockSaturatedOverlap_readout B₁ B₂ x.1 x.2
  have hc1 : ContMDiff IP₁ IR ∞ (fun x : AddCircle τ × U => (c x).1) :=
    (contMDiff_fst.comp hq).congr (fun x => (congrArg Prod.fst (hEq x)).symm)
  have hc2 : ContMDiff IP₁ I₂ ∞ (fun x : AddCircle τ × U => (c x).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (I:=IP₁) (I':=I₂) V (fun x : AddCircle τ × U => (c x).2)).mp
    exact ((contMDiff_subtype_val (I:=I₂) (U:=D₂)).comp (contMDiff_snd.comp hq)).congr
      (fun x => (congrArg (fun z : AddCircle τ × D₂ => z.2.1) (hEq x)).symm)
  have hc : ContMDiff IP₁ IP₂ ∞ c := hc1.prodMk hc2
  have hAxis : ContMDiff I₁ IP₁ ∞ (fun w : U => ((0:AddCircle τ),w)) :=
    contMDiff_const.prodMk contMDiff_id
  change ContMDiff IP₁ IP₂ ∞ c ∧
    ContMDiff I₁ IR ∞ (clockSaturatedOverlap_phase B₁ B₂) ∧
    ContMDiff I₁ I₂ ∞ (clockSaturatedOverlap_transverse B₁ B₂)
  refine ⟨hc,(hc1.comp hAxis).congr ?_,hc2.comp hAxis⟩
  intro w
  exact (zero_add (clockSaturatedOverlap_phase B₁ B₂ w)).symm

/-- The whole-overlap transition and its inverse are the actual
native phase/transverse coordinate changes just proved. -/
def clockSaturatedOverlap_coordinatesDiffeomorph (hτ : 0<τ)
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁ σ₁ ε₁)
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂ σ₂ ε₂)
    (hF₁ : clockSaturatedNativeForwardSmooth (E:=E) hτ B₁)
    (hI₁ : clockSaturatedNativeInverseSmooth (E:=E) hτ B₁)
    (hF₂ : clockSaturatedNativeForwardSmooth (E:=E) hτ B₂)
    (hI₂ : clockSaturatedNativeInverseSmooth (E:=E) hτ B₂) :
    letI := actualAddCircleChartedSpace τ hτ
    let U := clockSaturatedOverlapDisk B₁ B₂
    let V := clockSaturatedOverlapDisk B₂ B₁
    letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
    letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
    Diffeomorph (ModelWithCorners.prod IR I₁) (ModelWithCorners.prod IR I₂)
      (AddCircle τ × U) (AddCircle τ × V) ∞ := by
  letI := actualAddCircleChartedSpace τ hτ
  let U := clockSaturatedOverlapDisk B₁ B₂
  let V := clockSaturatedOverlapDisk B₂ B₁
  letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
  letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
  exact ⟨clockSaturatedOverlap_coordinatesEquiv B₁ B₂,
    (clockSaturatedOverlap_nativeSmooth hτ B₁ B₂ hF₁ hI₂).1,
    (clockSaturatedOverlap_nativeSmooth hτ B₂ B₁ hF₂ hI₁).1⟩

/-- The true transverse transition itself is a native diffeomorphism
of the two exact cuts. No orbit quotient is being formed. -/
def clockSaturatedOverlap_transverseDiffeomorph (hτ : 0<τ)
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁ σ₁ ε₁)
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂ σ₂ ε₂)
    (hF₁ : clockSaturatedNativeForwardSmooth (E:=E) hτ B₁)
    (hI₁ : clockSaturatedNativeInverseSmooth (E:=E) hτ B₁)
    (hF₂ : clockSaturatedNativeForwardSmooth (E:=E) hτ B₂)
    (hI₂ : clockSaturatedNativeInverseSmooth (E:=E) hτ B₂) :
    let U := clockSaturatedOverlapDisk B₁ B₂
    let V := clockSaturatedOverlapDisk B₂ B₁
    letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
    letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
    Diffeomorph I₁ I₂ U V ∞ := by
  let U := clockSaturatedOverlapDisk B₁ B₂
  let V := clockSaturatedOverlapDisk B₂ B₁
  letI : ChartedSpace W₁ U := TopologicalSpace.Opens.instChartedSpace (H:=W₁) U
  letI : ChartedSpace W₂ V := TopologicalSpace.Opens.instChartedSpace (H:=W₂) V
  exact ⟨clockSaturatedOverlap_transverseEquiv B₁ B₂,
    (clockSaturatedOverlap_nativeSmooth hτ B₁ B₂ hF₁ hI₂).2.2,
    (clockSaturatedOverlap_nativeSmooth hτ B₂ B₁ hF₂ hI₁).2.2⟩

#print axioms clockSaturatedOverlap_nativeSmooth
#print axioms clockSaturatedOverlap_coordinatesDiffeomorph
#print axioms clockSaturatedOverlap_transverseDiffeomorph
end CannasHarness.Chapter28NativeClockSaturatedOverlap
