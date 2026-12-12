import CannasHarness.Chapter30ActualCrossWindowBetaMeasureTransport
import CannasHarness.Chapter30ActualBetaIsotropyRefinement

/-! Use the two genuine coset refinements to compare the ORIGINAL
coarse measures. On the same literal open of the original
quotient, the incoming group orders can be different; the local
refinement divisors are the same full point stabilizer order. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
open Ch30ActualLiteralSliceIsotropy Ch30ActualIsotropyBetaRefinement Ch30ActualEffectiveLinearModel

section Measure
variable {H₁ H₂ L₁ L₂ Q : Type*} [Group H₁] [Group H₂] [MulAction H₁ L₁] [MulAction H₂ L₂]
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace Q]
  [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace Q]
variable {x : L₁} {y : L₂}

structure ActualCrossWindowCoarseBetaMeasureLaws (K : Type*)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (V₁ : Opens L₁) (V₂ : Opens L₂)
    (U₁ : ActualFiniteIsotropyNeighborhood H₁ x) (U₂ : ActualFiniteIsotropyNeighborhood H₂ y)
    (O : Opens Q) (h₁ : p₁ '' (U₁.carrier:Set L₁)=(O:Set Q))
    (h₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q)) (σ₁ τ₁ : Measure L₁) (σ₂ τ₂ : Measure L₂) : Prop where
  order_left : Nat.card (MulAction.stabilizer H₁ x)=Nat.card K
  order_right : Nat.card (MulAction.stabilizer H₂ y)=Nat.card K
  refine_left : ActualBetaRefinementComparison H₁ p₁ V₁ U₁ O h₁ σ₁ τ₁
  refine_right : ActualBetaRefinementComparison H₂ p₂ V₂ U₂ O h₂ σ₂ τ₂
  unnormalized_small_push_agrees : Measure.map p₁ τ₁=Measure.map p₂ τ₂
  full_coarse_restrictions_agree :
    (actualFiniteChartPushforward H₁ p₁ σ₁).restrict O=(actualFiniteChartPushforward H₂ p₂ σ₂).restrict O
  full_on_same_literal_open :
    Measure.comap (Subtype.val : O→Q) (actualFiniteChartPushforward H₁ p₁ σ₁)=
      Measure.comap (Subtype.val : O→Q) (actualFiniteChartPushforward H₂ p₂ σ₂)

theorem actual_cross_window_coarse_beta_measure_laws [BorelSpace Q] (K : Type*)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (V₁ : Opens L₁) (V₂ : Opens L₂)
    (U₁ : ActualFiniteIsotropyNeighborhood H₁ x) (U₂ : ActualFiniteIsotropyNeighborhood H₂ y)
    (O : Opens Q) (h₁ : p₁ '' (U₁.carrier:Set L₁)=(O:Set Q))
    (h₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q)) (σ₁ τ₁ : Measure L₁) (σ₂ τ₂ : Measure L₂)
    (hN₁ : Nat.card (MulAction.stabilizer H₁ x)=Nat.card K)
    (hN₂ : Nat.card (MulAction.stabilizer H₂ y)=Nat.card K)
    (hL : ActualBetaRefinementComparison H₁ p₁ V₁ U₁ O h₁ σ₁ τ₁)
    (hR : ActualBetaRefinementComparison H₂ p₂ V₂ U₂ O h₂ σ₂ τ₂)
    (hM : Measure.map p₁ τ₁=Measure.map p₂ τ₂) :
    ActualCrossWindowCoarseBetaMeasureLaws K p₁ p₂ V₁ V₂ U₁ U₂ O h₁ h₂ σ₁ τ₁ σ₂ τ₂ := by
  have hSmall : actualFiniteChartPushforward (MulAction.stabilizer H₁ x) p₁ τ₁=
      actualFiniteChartPushforward (MulAction.stabilizer H₂ y) p₂ τ₂ := by
    unfold actualFiniteChartPushforward
    rw [hN₁,hN₂,hM]
  have hCoarse := hL.same_full_normalization.trans (hSmall.trans hR.same_full_normalization.symm)
  refine ⟨hN₁,hN₂,hL,hR,hM,hCoarse,?_⟩
  let j : O→Q := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe O.isOpen.measurableSet
  have hVal : j ⁻¹' (O:Set Q)=univ := by ext z; simp [j]
  have hm (σ : Measure Q) : Measure.comap j (σ.restrict O)=Measure.comap j σ := by
    rw [hj.comap_restrict,hVal,Measure.restrict_univ]
  exact (hm _).symm.trans ((congrArg (Measure.comap j) hCoarse).trans (hm _))
end Measure

section Native
variable {H₁ H₂ E F L₁ L₂ Q : Type*} [Group H₁] [Group H₂] [MulAction H₁ L₁] [MulAction H₂ L₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace L₁] [ChartedSpace E L₁] [IsManifold 𝓘(ℝ,E) ∞ L₁]
  [TopologicalSpace L₂] [ChartedSpace F L₂] [IsManifold 𝓘(ℝ,F) ∞ L₂]
  [TopologicalSpace Q] [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace Q] {m : ℕ}

def ActualCrossWindowCoarseBetaAgreement (K : Type*)
    (α : SymplecticForm E L₁) (β : SymplecticForm F L₂)
    (a₁ : RealCoordinates (2*m)≃L[ℝ]E) (a₂ : RealCoordinates (2*m)≃L[ℝ]F)
    (u : L₁) (v : L₂) (V₁ : Opens L₁) (V₂ : Opens L₂)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (x : L₁) (y : L₂) : Prop :=
  ∃ (U₁ : ActualFiniteIsotropyNeighborhood H₁ x) (U₂ : ActualFiniteIsotropyNeighborhood H₂ y)
    (O : Opens Q) (hO₁ : p₁ '' (U₁.carrier:Set L₁)=(O:Set Q))
    (hO₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q)),
    p₁ x∈O ∧ p₂ y∈O ∧ (O:Set Q)⊆(p₁ '' (V₁:Set L₁)) ∩ (p₂ '' (V₂:Set L₂)) ∧
      ActualCrossWindowCoarseBetaMeasureLaws K p₁ p₂ V₁ V₂ U₁ U₂ O hO₁ hO₂
        (actualBetaNativeWindowMeasure α a₁ u V₁) (actualBetaNativeWindowMeasure α a₁ u U₁.carrier)
        (actualBetaNativeWindowMeasure β a₂ v V₂) (actualBetaNativeWindowMeasure β a₂ v U₂.carrier)
end Native

#print axioms ActualCrossWindowCoarseBetaMeasureLaws
#print axioms actual_cross_window_coarse_beta_measure_laws
#print axioms ActualCrossWindowCoarseBetaAgreement
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
