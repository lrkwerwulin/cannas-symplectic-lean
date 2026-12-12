import CannasHarness.Chapter28ActualSaturatedComparisonTwoCornerPhases

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section
open Set Function Module Metric
open scoped ContDiff Manifold
namespace RawActualOriginalTwoSlotOverlapPhase
open CannasHarness.Chapter28ActualSaturatedComparisonTwoCornerPhases
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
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

local notation "I₁" => Fin 3
local notation "J" => Fin 1
local notation "N" => Fin 4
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

/-- At the literal center of the first complex axis no division
by that coordinate is available; the true second circle symmetry
of the original function still fixes the nameable phase there. -/
theorem actualSecondCircle_preservesFirstPhase_onCollapsedFirstAxis
    (f:TwoComplexParameters ℝ→Complex)
    (hf:ContDiffOn ℝ ∞ f (twoComplexRadiusBox (univ:Set ℝ) 1 1))
    (he:ActualCircleRotationEquivariantOn f (twoComplexRadiusBox (univ:Set ℝ) 1 1))
    (hi:∀a:Circle,∀x∈twoComplexRadiusBox (univ:Set ℝ) 1 1,f (actualTwoSecondRotation a x)=f x)
    (a:Circle) (p:ℝ) (z:Complex) (hz:‖z‖≤1) :
    actualCircleRadialFactor (complexRadiusBox (univ:Set ℝ) 1) 1 f ((p,(a:Complex)*z),0)=
      actualCircleRadialFactor (complexRadiusBox (univ:Set ℝ) 1) 1 f ((p,z),0) := by
  have hz' : z∈Metric.closedBall (0:Complex) 1 := mem_closedBall_zero_iff.mpr hz
  exact actualTwoFirstPhase_invariantInSecondSlot univ 1 1 zero_lt_one zero_lt_one
    isClosed_univ convex_univ (by simp) f hf he hi a ((p,z),0)
    ⟨⟨mem_univ p,hz'⟩,le_rfl,by norm_num⟩

variable {E M E' M':Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- A third marked weight is retained as a natural parameter,
while the chosen first two weights use the same true corner
of the same original saturated symplectic comparison. -/
theorem threeActiveWeights_actualComparison_twoJointCenterPhases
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
       (1,0)∈δ.source ∧ ActualStockTwoCenterPhases δ (0:I₁) (1:I₁) (by decide)) := by
  obtain ⟨O,b,hO,hc,hS,_hT,_hEq,hP,hX,hPh⟩ :=
    exists_actualSaturatedComparison_withTwoJointCenterPhases ψ Ω μ hψ hμ
      ψ' Ω' μ' hψ' hμ' B R hR H χ hMark A A' hCenter hConn hConn'
  exact ⟨O,b,hO,hc,hS,hP,hX,hPh 0 1 (by decide)⟩

#print axioms actualSecondCircle_preservesFirstPhase_onCollapsedFirstAxis
#print axioms threeActiveWeights_actualComparison_twoJointCenterPhases
end RawActualOriginalTwoSlotOverlapPhase
