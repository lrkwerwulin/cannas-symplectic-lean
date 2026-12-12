import CannasHarness.Chapter28ActualSignedChartAffineEntry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualOriginalWholeStockSignedChart
open CannasHarness.Chapter28ActualSignedChartAffineEntry

variable {N I J Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel N
local notation "Dₗ" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→ℂ)
local notation "V" => Y×W
local notation "V'" => F×W
local notation "X" => L×V
local notation "X'" => L×V'
local notation "Iₓ" => 𝓘(ℝ,Dₗ×V)
local notation "Iₓ'" => 𝓘(ℝ,Dₗ×V')
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => actualStockTransverseRotation Y
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance rawMixedAtlas : ChartedSpace (Dₗ×V) X := prodChartedSpace Dₗ L V V
local instance affineMixedAtlas : ChartedSpace (Dₗ×V') X' := prodChartedSpace Dₗ L V' V'

/-- This is the actual input to the native marked symplectic comparison,
constructed from the unnormalized original equivariant raw tube and
signed center data. Neither its quadratic tail nor its affine native
moment formula is presumed. The complete original center and subgroup
marking are retained. -/
theorem exists_actualOriginalStockAffineChartFromRawTube
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (e₀:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hAxis:∀l:L,(l,0)∈e₀.source)
    (hAct:∀(l:L)(t:C)(x:X),x∈e₀.source→
      (l*x.1,T t x.2)∈e₀.source ∧ e₀ (l*x.1,T t x.2)=
        ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) t) (e₀ x))
    (P:Y≃L[ℝ]F)
    (hFree:∀(y:Y)(j:J),
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      Form.eval₂ η.form (e₀ (1,0)) (ψ.fundamental (actualStockPeriodExponentialJet (R (Sum.inr j))) (e₀ (1,0)))
        (d (0,(y,0)))=P y j)
    (hPos:∀i:I,
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      0<Form.eval₂ η.form (e₀ (1,0)) (d (0,eₐ i 1)) (d (0,eₐ i Complex.I))) :
    ∃ U:Set V',IsOpen U ∧ (0:V')∈U ∧
      ∃ A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
        (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ,
        A.nativeChart.source=(univ:Set L)×ˢU ∧ A.nativeChart.target⊆e₀.target ∧
        ∀l:L,A.nativeChart (l,0)=e₀ (l,0) := by
  let ξ : J→D := fun j↦actualStockPeriodExponentialJet (R (Sum.inr j))
  obtain ⟨U,hU,h0,e,hS,hT,hZ,hEq,hRead⟩ := exists_actualOriginalWholeStockSignedChart ψ η hη μ hμ
    (fun n i↦B (Sum.inl i) n) ξ (actualBookStockFreeMonomial B) e₀ hAxis hAct P hFree hPos
  have heA (l:L) : (l,(0:V'))∈e.source := by
    rw [hS]
    exact ⟨mem_univ _,h0⟩
  have hF (x:X') (hx:x∈e.source) (j:J) :
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inr j)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j := by
    rw [hZ 1]
    exact (hRead x hx).1 j
  have hA (x:X') (hx:x∈e.source) (i:I) :
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inl i)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inl i)))-Complex.normSq (x.2.2 i) := by
    rw [hZ 1,←hR (Sum.inl i)]
    exact (hRead x hx).2 i
  let A := actualStockAffineEntryOfSigned ψ μ B R H χ hMark e heA hEq hF hA
  exact ⟨U,hU,h0,A,hS,hT,hZ⟩

#print axioms exists_actualOriginalStockAffineChartFromRawTube
end CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
