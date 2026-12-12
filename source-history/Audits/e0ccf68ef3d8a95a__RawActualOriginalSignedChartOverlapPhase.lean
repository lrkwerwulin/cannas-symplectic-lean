import CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalSignedChartOverlapPhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualSaturatedComparisonCenterAxisPhase

local notation "I₁" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I₁→Complex)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V★" => (Dɢ→L[ℝ]ℝ)
local notation "C" => (I₁→Circle)
local notation "X" => (L×(F×W))
local notation "P" => StockSelectedAxisParameters J (0:I₁)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

theorem actualSecondWeight_remainsOrdinaryParameter_whenFirstRotates
    (l:L) (a:Circle) (x:P × Complex) :
    (actualStockNativeAxisInsert (0:I₁) l (x.1,(a:Complex)*x.2)).2.2 0=(a:Complex)*x.2 ∧
    (actualStockNativeAxisInsert (0:I₁) l (x.1,(a:Complex)*x.2)).2.2 1=x.1.2.2 ⟨1,by decide⟩ := by
  constructor
  · exact actualStockNativeAxisInsert_read (0:I₁) l (x.1,(a:Complex)*x.2)
  · change actualStockSelectedAxisJoin (0:I₁) (x.1.2.2,(a:Complex)*x.2) 1=
      x.1.2.2 ⟨1,by decide⟩
    exact actualStockSelectedAxisJoin_other (i:=(0:I₁)) (j:=(1:I₁)) (by decide) _ _

variable {E M E' M':Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- Actual six-real-dimensional stock shape, with both weights
present. The chosen first-slot phase uses the same actual
saturated comparison and no supplied axis-overlap point. -/
theorem twoActiveWeights_actualComparison_firstCenterPhase
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→V★)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (ψ':SmoothAction Dɢ G E' M') (Ω':SymplecticForm E' M') (μ':M'→V★)
    (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (B:Basis (I₁⊕J) ℤ (N→ℤ)) (R:Basis (I₁⊕J) ℝ (N→ℝ))
    (hR:∀j:I₁⊕J,realIntegerLatticePoint (B j)=R j)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I₁ H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I₁) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I₁ H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I₁) 1 ψ' μ')
    (hCenter:μ (A.nativeChart (1,0))=μ' (A'.nativeChart (1,0)))
    (hConn:IsPreconnected (μ ⁻¹' ({μ (A.nativeChart (1,0))}:Set V★)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (A'.nativeChart (1,0))}:Set V★))) :
    ∃ (O:Set V★)(b:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ (A.nativeChart (1,0))∈O ∧ b.source=μ ⁻¹' O ∧
      (∀x∈b.source,μ' (b x)=μ x ∧ Form.pullback (E:=E) («F»:=E') (b:M→M') Ω'.form x=Ω.form x) ∧
      (let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
       (1,0)∈δ.source ∧ ActualStockSelectedCenterPhase δ (0:I₁)) := by
  obtain ⟨O,b,hO,hc,hS,_hT,_hEq,hP,hX,hPh⟩ :=
    exists_actualSaturatedComparison_withSelectedCenterPhases ψ Ω μ hψ hμ
      ψ' Ω' μ' hψ' hμ' B R hR H χ hMark A A' hCenter hConn hConn'
  exact ⟨O,b,hO,hc,hS,hP,hX,hPh 0⟩

#print axioms actualSecondWeight_remainsOrdinaryParameter_whenFirstRotates
#print axioms twoActiveWeights_actualComparison_firstCenterPhase
end RawActualOriginalSignedChartOverlapPhase
