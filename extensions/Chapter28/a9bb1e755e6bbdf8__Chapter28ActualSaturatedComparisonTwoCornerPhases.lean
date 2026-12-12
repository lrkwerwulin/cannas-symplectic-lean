import CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases
import CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSaturatedComparisonTwoCornerPhases
open CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase
open CannasHarness.Chapter28ActualStockTwoAxisParameters
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
open CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "V★" => (Dɢ→L[ℝ]ℝ)
local notation "Pₐ" => StockSelectedAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

def ActualStockTwoCenterPhases (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i j:I) (h:j≠i) : Prop :=
  let x₀ : X := (1,0)
  let p := actualStockTwoAxisRead i j h x₀.1 x₀
  let K := actualStockTwoAxisInsert i j h x₀.1
  ∃r>0,let Box := closedBall p r
    twoComplexRadiusBox Box r r⊆actualStockTwoAxisInput i j h x₀.1 ∧
    MapsTo K (twoComplexRadiusBox Box r r) δ.source ∧
    ActualTwoSquaredPhasesOn Box r (fun x↦(δ (K x)).2.2 i) (fun x↦(δ (K x)).2.2 j)

variable {E M E' M':Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The same constructed saturated comparison has a real corner
box for each pair of original active coordinates at its common
center. Center-overlap membership is already derived from the true
center orbit; in each pair both phases and their derivatives live
on the one common box. This does not identify a single jointly
squared box for more than the chosen pair. -/
theorem exists_actualSaturatedComparison_withTwoJointCenterPhases
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→V★)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (ψ':SmoothAction Dɢ G E' M') (Ω':SymplecticForm E' M') (μ':M'→V★)
    (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀j:I⊕J,realIntegerLatticePoint (B j)=R j)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (hCenter:μ (A.nativeChart (1,0))=μ' (A'.nativeChart (1,0)))
    (hConn:IsPreconnected (μ ⁻¹' ({μ (A.nativeChart (1,0))}:Set V★)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (A'.nativeChart (1,0))}:Set V★))) :
    ∃ (O:Set V★)(b:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ (A.nativeChart (1,0))∈O ∧ b.source=μ ⁻¹' O ∧ b.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ'.action g (b x)) ∧
      (∀x∈b.source,μ' (b x)=μ x ∧ Form.pullback (E:=E) («F»:=E') (b:M→M') Ω'.form x=Ω.form x) ∧
      (let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
       (1,0)∈δ.source ∧ ∀(i j:I)(h:j≠i),ActualStockTwoCenterPhases δ i j h) := by
  obtain ⟨O,b,hO,hq,hS,hT,hB,hLast,hX,_hOne⟩ :=
    exists_actualSaturatedComparison_withSelectedCenterPhases ψ Ω μ hψ hμ ψ' Ω' μ' hψ' hμ'
      B R hR H χ hMark A A' hCenter hConn hConn'
  refine ⟨O,b,hO,hq,hS,hT,hB,hLast,hX,?_⟩
  intro i j h
  have hC (k:I) :
      μ (A.nativeChart (1,0)) (actualStockPeriodExponentialJet (R (Sum.inl k)))=
      μ' (A'.nativeChart (1,0)) (actualStockPeriodExponentialJet (R (Sum.inl k))) :=
    congrArg (fun v:V★↦v (actualStockPeriodExponentialJet (R (Sum.inl k)))) hCenter
  exact exists_actualOriginalAffineOverlapTwoSquaredPhases ψ μ ψ' μ' B R H χ hMark A A'
    b hB (fun x hx↦(hLast x hx).1) i j h (hC i) (hC j) (1,0) hX rfl rfl

#print axioms exists_actualSaturatedComparison_withTwoJointCenterPhases
end CannasHarness.Chapter28ActualSaturatedComparisonTwoCornerPhases
