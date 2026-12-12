import CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
import CannasHarness.Chapter28ActualStockGaugeAttainedMoment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockGaugeAttainedMoment
open CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => ActualGaugeStockSpace I J
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- The original stock chart target is invariant under the
original full torus, by the actual surjective integral mark. -/
theorem actualOriginalGaugeStockChartTarget_stable
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (a:G) (q:M) (hq:q∈A.affine.nativeChart.target) :
    ψ.action a q∈A.affine.nativeChart.target := by
  let e := A.affine.nativeChart
  obtain ⟨α,rfl⟩ := (actualStockOverlapPairMark_bijective A.lattice).2 a
  obtain ⟨hx,he⟩ := actualOriginalStockGaugeChart_pairAction ψ μ A α (e.symm q) (e.map_target hq)
  have hq' : e (e.symm q)=q := e.right_inv hq
  exact (he.trans (congrArg (ψ.action (actualStockOverlapPairMark A.lattice α)) hq')) ▸ e.map_source hx

/-- Invariance of the *whole actual original comparison window*,
not just of its intersection with a formal moment region. -/
theorem actualOriginalGaugeChartWindow_stable
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (b:T) (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (a:G) (q:M) (hq:q∈actualOriginalGaugeChartWindow A.affine.nativeChart b) :
    ψ.action a q∈actualOriginalGaugeChartWindow A.affine.nativeChart b := by
  have h₀ := actualOriginalGaugeStockChartTarget_stable ψ μ A a q hq.1
  obtain ⟨h₁,he⟩ := hb a q hq.2.1
  have h₂ := actualOriginalGaugeStockChartTarget_stable ψ μ A a (b q) hq.2.2
  refine ⟨h₀,h₁,?_⟩
  change b (ψ.action a q)∈A.affine.nativeChart.target
  rw [he]
  exact h₂

/-- The explicit continuous meridian of the original chart,
with the calibrated free affine tail restored. Its domain is
the attained physical moment image, including zero coordinates. -/
def actualOriginalGaugeWindowMeridian
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ) (b:T) :
    (μ '' actualOriginalGaugeChartWindow A.affine.nativeChart b)→M :=
  let e := A.affine.nativeChart
  let c := μ (e (1,0))
  fun v↦e (actualStockMomentMeridianSection A.realBasis c A.affine.coframe A.affine.tail A.affine.tail_smooth v.val)

/-- At every actual witness, the same original meridian lies in
its literal original orbit. This requires no assertion about
global original moment fibers. -/
theorem actualOriginalGaugeWindowMeridian_sameOrbit
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ) (b:T)
    (v:μ '' actualOriginalGaugeChartWindow A.affine.nativeChart b)
    (q:M) (hq:q∈actualOriginalGaugeChartWindow A.affine.nativeChart b) (hv:μ q=v.val) :
    ∃a:G,actualOriginalGaugeWindowMeridian ψ μ A b v=ψ.action a q := by
  let e := A.affine.nativeChart
  let x := e.symm q
  have hx : x∈e.source := e.map_target hq.1
  have he : e x=q := e.right_inv hq.1
  let f := actualStockMomentMeridianSection A.realBasis (μ (e (1,0))) A.affine.coframe A.affine.tail A.affine.tail_smooth
  obtain ⟨a,ha⟩ := actualStockMomentMeridianSection_is_pairOrbit ψ μ hInv A.lattice A.realBasis A.isotropy
    A.characters A.mark A.affine x hx
  have hv' : μ (e x)=v.val := (congrArg μ he).trans hv
  change f (μ (e x))=actualStockOverlapPairAction a x at ha
  have h := (actualOriginalStockGaugeChart_pairAction ψ μ A a x hx).2
  refine ⟨actualStockOverlapPairMark A.lattice a,?_⟩
  change e (f v.val)=ψ.action (actualStockOverlapPairMark A.lattice a) q
  exact (congrArg (fun z:V↦e (f z)) hv').symm.trans
    ((congrArg (fun z:X↦e z) ha).trans (h.trans (congrArg (ψ.action (actualStockOverlapPairMark A.lattice a)) he)))

/-- The canonical actual section is genuinely continuous into
the original manifold, lands in the true original comparison
window, and is right-inverse to its original physical moment. -/
theorem actualOriginalGaugeWindowMeridian_section
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (b:T) (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    let U := actualOriginalGaugeChartWindow A.affine.nativeChart b
    let s := actualOriginalGaugeWindowMeridian ψ μ A b
    Continuous s ∧ ∀v:μ '' U,s v∈U ∧ μ (s v)=v.val := by
  intro U s
  let e := A.affine.nativeChart
  let f := actualStockMomentMeridianSection A.realBasis (μ (e (1,0))) A.affine.coframe A.affine.tail A.affine.tail_smooth
  have hf (v:μ '' U) : f v.val∈e.source := by
    obtain ⟨q,hq,hv⟩ := v.property
    let x := e.symm q
    have hx : x∈e.source := e.map_target hq.1
    obtain ⟨a,ha⟩ := actualStockMomentMeridianSection_is_pairOrbit ψ μ hInv A.lattice A.realBasis A.isotropy
      A.characters A.mark A.affine x hx
    have he : μ (e x)=v.val := (congrArg μ (e.right_inv hq.1)).trans hv
    change f (μ (e x))=actualStockOverlapPairAction a x at ha
    have hfA : f v.val=actualStockOverlapPairAction a x := (congrArg f he).symm.trans ha
    exact hfA.symm ▸ (actualOriginalStockGaugeChart_pairAction ψ μ A a x hx).1
  have hc : Continuous (fun v:μ '' U↦f v.val) :=
    (actualStockMomentMeridianSection_continuous A.realBasis (μ (e (1,0))) A.affine.coframe A.affine.tail A.affine.tail_smooth).comp continuous_subtype_val
  refine ⟨e.contMDiffOn_toFun.continuousOn.comp_continuous hc hf,?_⟩
  intro v
  obtain ⟨q,hq,hv⟩ := v.property
  obtain ⟨a,ha⟩ := actualOriginalGaugeWindowMeridian_sameOrbit ψ μ hInv A b v q hq hv
  refine ⟨?_,(congrArg μ ha).trans ((hInv a q).trans hv)⟩
  change actualOriginalGaugeWindowMeridian ψ μ A b v∈actualOriginalGaugeChartWindow A.affine.nativeChart b
  rw [ha]
  exact actualOriginalGaugeChartWindow_stable ψ μ A b hb a q hq

#print axioms actualOriginalGaugeStockChartTarget_stable
#print axioms actualOriginalGaugeChartWindow_stable
#print axioms actualOriginalGaugeWindowMeridian_sameOrbit
#print axioms actualOriginalGaugeWindowMeridian_section
end CannasHarness.Chapter28ActualOriginalWindowMeridianSection
