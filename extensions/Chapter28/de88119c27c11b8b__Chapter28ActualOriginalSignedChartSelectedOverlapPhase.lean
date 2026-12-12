import CannasHarness.Chapter28ActualStockSelectedAxisParameters
import CannasHarness.Chapter28ActualNativeSingularOverlapPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualNativeSingularOverlapPhase

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Pₐ" => StockSelectedAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Read the actual transition in the original native angular and
all unselected complex coordinates. No target coordinate chart or
enlarged overlap is chosen. The source neighborhood is taken inside
both actual source windows. -/
theorem exists_actualStockNativeSelectedAxisPhase
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I)
    (hEq:∀x∈δ.source,∀a:Circle,actualStockSingleRotate i a x∈δ.source ∧
      δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x))
    (hRad:∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖)
    (x₀:X) (hx₀:x₀∈δ.source) (hZero:x₀.2.2 i=0) :
    let p := actualStockAxisParameterRead i x₀.1 x₀
    let K := actualStockNativeAxisInsert i x₀.1
    ∃r>0,let Box := closedBall p r
      complexRadiusBox Box r⊆actualStockNativeAxisInput i x₀.1 ∧
      MapsTo K (complexRadiusBox Box r) δ.source ∧
      ∃a:Pₐ i×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox Box r) ∧
        (∀x∈squaredRadiusBox Box r,‖a x‖=1) ∧
        (∀x∈complexRadiusBox Box r,(x.1,‖x.2‖^2)∈squaredRadiusBox Box r ∧
          (δ (K x)).2.2 i=x.2*a (x.1,‖x.2‖^2)) ∧
        a (p,0)=fderiv ℝ (fun x:Pₐ i × Complex↦(δ (K x)).2.2 i) (p,0) (0,1) := by
  let p := actualStockAxisParameterRead i x₀.1 x₀
  let K := actualStockNativeAxisInsert i x₀.1
  let V := actualStockNativeAxisInput i x₀.1
  let U := V∩K ⁻¹' δ.source
  let g : Pₐ i × Complex→Complex := fun x↦(δ (K x)).2.2 i
  have hV : IsOpen V := actualStockNativeAxisInput_open i x₀.1
  have hK : ContMDiffOn 𝓘(ℝ,Pₐ i × Complex) Iₓ ∞ K V :=
    actualStockNativeAxisInsert_smoothOn i x₀.1
  have hU : IsOpen U := hK.continuousOn.isOpen_inter_preimage hV δ.open_source
  have hId : K (p,0)=x₀ := by
    have h := actualStockNativeAxisInsert_recovers i x₀
    rw [hZero] at h
    exact h
  have hpU : (p,0)∈U := by
    refine ⟨actualStockNativeAxisInput_center i x₀ 0,?_⟩
    change K (p,0)∈δ.source
    rw [hId]
    exact hx₀
  have hg : ContDiffOn ℝ ∞ g U :=
    ((actualStockNativeAxisEvaluation_smooth (J:=J) i).comp_contMDiffOn
      (δ.contMDiffOn_toFun.comp (hK.mono inter_subset_left) inter_subset_right)).contDiffOn
  have hG : ActualCircleRotationEquivariantOn g U := by
    intro a x hx
    change (δ (K (x.1,(a:Complex)*x.2))).2.2 i=(a:Complex)*(δ (K x)).2.2 i
    have hs := (hEq (K x) hx.2 a).2
    have hR : K (x.1,(a:Complex)*x.2)=actualStockSingleRotate i a (K x) :=
      actualStockNativeAxisInsert_rotate i x₀.1 a x
    rw [hR,hs,actualStockSingleRotate_read]
  have hN (x:Pₐ i × Complex) (hx:x∈U) : ‖g x‖=‖x.2‖ := by
    change ‖(δ (K x)).2.2 i‖=‖x.2‖
    rw [hRad (K x) hx.2,actualStockNativeAxisInsert_read]
  obtain ⟨r,hr,hrU,a,ha,hUnit,hEqA,hFirst⟩ :=
    exists_actualCircleRadialPhase_onOpenOverlap U hU g hg hG hN p hpU
  exact ⟨r,hr,fun _ hx↦(hrU hx).1,fun _ hx↦(hrU hx).2,a,ha,hUnit,hEqA,hFirst⟩

variable {N E M E' M':Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Genuine one-slot phase on the overlap of two actual original
normalized affine charts and an original comparison. The phase
laws are consequences of the literal marked action and moment
component, not supplied as transition hypotheses. The chart-center
component is assumed equal and the point is in the shared open
overlap with that coordinate collapsed. -/
theorem exists_actualOriginalAffineChartOverlapSelectedPhase
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (ψ':SmoothAction Dɢ G E' M') (μ':M'→Dɢ→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ'.action g (b q))
    (hbμ:∀q∈b.source,μ' (b q)=μ q)
    (i:I) (hCenter:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ)
    (x₀:X) (hx₀:x₀∈(actualNativeMarkedTransition A.nativeChart b A'.nativeChart).source)
    (hZero:x₀.2.2 i=0) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let p := actualStockAxisParameterRead i x₀.1 x₀
    let K := actualStockNativeAxisInsert i x₀.1
    ∃r>0,let Box := closedBall p r
      complexRadiusBox Box r⊆actualStockNativeAxisInput i x₀.1 ∧
      MapsTo K (complexRadiusBox Box r) δ.source ∧
      ∃a:Pₐ i×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox Box r) ∧
        (∀x∈squaredRadiusBox Box r,‖a x‖=1) ∧
        (∀x∈complexRadiusBox Box r,(x.1,‖x.2‖^2)∈squaredRadiusBox Box r ∧
          (δ (K x)).2.2 i=x.2*a (x.1,‖x.2‖^2)) ∧
        a (p,0)=fderiv ℝ (fun x:Pₐ i × Complex↦(δ (K x)).2.2 i) (p,0) (0,1) := by
  let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
  have hh := actualStockAffineOverlap_selectedAxis_laws ψ μ ψ' μ' B R H χ hMark A A' b hb hbμ i hCenter
  exact exists_actualStockNativeSelectedAxisPhase δ i (fun x hx↦(hh x hx).1) (fun x hx↦(hh x hx).2)
    x₀ hx₀ hZero

#print axioms exists_actualStockNativeSelectedAxisPhase
#print axioms exists_actualOriginalAffineChartOverlapSelectedPhase
end CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
