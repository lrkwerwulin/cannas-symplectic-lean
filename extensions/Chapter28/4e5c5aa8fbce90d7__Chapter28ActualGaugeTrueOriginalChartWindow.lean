import CannasHarness.Chapter28ActualNativeStockPositiveFree
import CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
import CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
open CannasHarness.Chapter28ActualNativeStockPositiveFree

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
local notation "Aₓ" => PartialDiffeomorph Iₓ Iₘ X M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- A real original point and its image under the same partial
comparison must both lie in this original chart. An overlap of
ambient moment windows alone is not this domain. -/
def actualOriginalGaugeChartWindow (e:Aₓ) (b:T) : Set M :=
  e.target∩(b.source∩b ⁻¹' e.target)

omit [Fintype N] in
theorem actualOriginalGaugeChartWindow_isOpen (e:Aₓ) (b:T) :
    IsOpen (actualOriginalGaugeChartWindow e b) :=
  e.open_target.inter
    (b.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage b.open_source e.open_target)

omit [Fintype N] in
theorem actualOriginalGaugeChartWindow_inverse_source
    (e:Aₓ) (b:T) (q:M) (hq:q∈actualOriginalGaugeChartWindow e b) :
    e.symm q∈(actualNativeMarkedTransition e b e).source := by
  apply (actualNativeMarkedTransition_source e b e (e.symm q)).mpr
  have he : e (e.symm q)=q := e.right_inv hq.1
  have ht : b q∈e.target := hq.2.2
  exact ⟨e.map_target hq.1,he.symm ▸ hq.2.1,he.symm ▸ ht⟩

omit [Fintype N] in
theorem actualOriginalGaugeChartWindow_source_mapsTo (e:Aₓ) (b:T) :
    MapsTo e (actualNativeMarkedTransition e b e).source (actualOriginalGaugeChartWindow e b) := by
  intro x hx
  obtain ⟨he,hb,ht⟩ := (actualNativeMarkedTransition_source e b e x).mp hx
  exact ⟨e.map_source he,hb,ht⟩

omit [Fintype N] in
/-- Moment image of this stock overlap is exactly the moment image
of the actual original window, with witnesses in both directions. -/
theorem actualOriginalGaugeChartWindow_momentImage (e:Aₓ) (b:T) (μ:M→V) :
    actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)=
      μ '' actualOriginalGaugeChartWindow e b := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,actualOriginalGaugeChartWindow_source_mapsTo e b hx,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨e.symm q,actualOriginalGaugeChartWindow_inverse_source e b q hq,congrArg μ (e.right_inv hq.1)⟩

def actualOriginalGaugeChartMomentProjection (e:Aₓ) (b:T) (μ:M→V)
    (q : μ '' actualOriginalGaugeChartWindow e b) :
    actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e) :=
  ⟨q.val,(actualOriginalGaugeChartWindow_momentImage e b μ).symm ▸ q.property⟩

/-- Read the actual downstairs gauge directly in the original
torus, on the original physical range of its true window. -/
def actualOriginalGaugeChartWindowPhase
    (e:Aₓ) (b:T) (μ:M→V) (B:Basis (I⊕J) ℤ (N→ℤ))
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e)) :
    (μ '' actualOriginalGaugeChartWindow e b)→G :=
  actualStockOverlapPairMark B∘g.down∘actualOriginalGaugeChartMomentProjection e b μ

theorem actualOriginalGaugeChartWindowPhase_continuous
    (e:Aₓ) (b:T) (μ:M→V) (B:Basis (I⊕J) ℤ (N→ℤ))
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e)) :
    Continuous (actualOriginalGaugeChartWindowPhase e b μ B g) :=
  (actualStockOverlapPairMark_smooth B).continuous.comp
    (g.downstairs.1.comp (continuous_subtype_val.subtype_mk _))

/-- Native comparison identity after passing to the original
moment image, with both genuine chart memberships still in force. -/
theorem actualOriginalGaugeChartWindowPhase_action
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (b:T) (hμ:∀q∈b.source,μ (b q)=μ q) :
    let e := A.affine.nativeChart
    ∀g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e),
      ∀q∈actualOriginalGaugeChartWindow e b,
      ∀hq:μ q∈μ '' actualOriginalGaugeChartWindow e b,
        b q=ψ.action (actualOriginalGaugeChartWindowPhase e b μ A.lattice g ⟨μ q,hq⟩) q := by
  intro e g q hq hv
  let δ := actualNativeMarkedTransition e b e
  let x : actualStockGaugeOpen δ := ⟨e.symm q,actualOriginalGaugeChartWindow_inverse_source e b q hq⟩
  have hRead : e x.val=q := e.right_inv hq.1
  have h := actualOriginalSelfComparison_isPhysicalGauge ψ μ hInv A.lattice A.realBasis A.isotropy A.characters
    A.mark A.affine b hμ g.native g.native_property g.down g.downstairs x
  have hProj : actualStockGaugeMomentProjection δ (μ∘e) x=
      actualOriginalGaugeChartMomentProjection e b μ ⟨μ q,hv⟩ := Subtype.ext (congrArg μ hRead)
  change b (e x.val)=ψ.action (actualStockOverlapPairMark A.lattice
      (g.down (actualStockGaugeMomentProjection δ (μ∘e) x))) (e x.val) at h
  rw [hProj,hRead] at h
  exact h

omit [Fintype N] in
/-- Density transfers to any true open original subwindow of the
chart target. No condition on the closure of an ambient moment
window is used. -/
theorem actualOriginalGaugePositive_subset_closure
    (e:Aₓ) (U:Set M) (hU:IsOpen U) (hT:U⊆e.target) :
    let P := U∩e.symm ⁻¹' ActualStockPositiveAxes I J
    IsOpen P ∧ U⊆closure P := by
  intro P
  have hOpen : IsOpen (e.target∩e.symm ⁻¹' ActualStockPositiveAxes I J) :=
    e.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage e.open_target actualStockPositiveAxes_isOpen
  have hEq : P=U∩(e.target∩e.symm ⁻¹' ActualStockPositiveAxes I J) := by
    ext q
    exact ⟨fun h↦⟨h.1,hT h.1,h.2⟩,fun h↦⟨h.1,h.2.2⟩⟩
  refine ⟨hEq.symm ▸ hU.inter hOpen,?_⟩
  intro q hq
  let W₀ := e.source∩e ⁻¹' U
  let x := e.symm q
  have hW : IsOpen W₀ :=
    e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage e.open_source hU
  have hx₀ : x∈e.source := e.map_target (hT hq)
  have he : e x=q := e.right_inv (hT hq)
  have hx : x∈W₀ := ⟨hx₀,show e x∈U from he.symm ▸ hq⟩
  have hxD : x∈closure (ActualStockPositiveAxes I J∩W₀) :=
    by simpa only [Set.inter_comm] using actualStockPositiveAxes_dense.open_subset_closure_inter hW hx
  have hE := mem_closure_image
    ((e.contMDiffOn_toFun.continuousOn x hx₀).continuousAt (e.open_source.mem_nhds hx₀)) hxD
  have hIm : e '' (ActualStockPositiveAxes I J∩W₀)⊆P := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨hy.2.2,?_⟩
    change e.symm (e y)∈ActualStockPositiveAxes I J
    exact (e.left_inv hy.2.1).symm ▸ hy.1
  exact he ▸ closure_mono hIm hE

#print axioms actualOriginalGaugeChartWindow_isOpen
#print axioms actualOriginalGaugeChartWindow_inverse_source
#print axioms actualOriginalGaugeChartWindow_momentImage
#print axioms actualOriginalGaugeChartWindowPhase_continuous
#print axioms actualOriginalGaugeChartWindowPhase_action
#print axioms actualOriginalGaugePositive_subset_closure
end CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
