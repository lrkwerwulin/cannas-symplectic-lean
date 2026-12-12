import CannasHarness.Chapter28ActualRepeatedComparisonCommonAnchor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold Topology
namespace RawActualRepeatedCommonAnchorPotential
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
open CannasHarness.Chapter28ActualCornerPeriodDifference
open CannasHarness.Chapter28ActualMarkedGeneratingPotentialTriangle
open CannasHarness.Chapter28ActualRepeatedComparisonCommonAnchor

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "ep" => (actualStockCornerPairPeriodExp : Uᵃ→((J→Circle)×(I→Circle)))

/-- Large real angles can make several full turns while the exact
continuous centered lift still adds as a real angle, not mod 1. -/
theorem raw_actualPeriodPair_manyTurns_exactRealSum
    (w:ℝ→Uᵃ) (hw:ContinuousOn w (Icc (0:ℝ) 2)) (hz:w 0=0)
    (h:∀t∈Icc (0:ℝ) 2,ep (w t)=ep (fun _↦4*t)*ep (fun _↦2*t)) :
    w 2 (Sum.inl (0:I))=12 := by
  let a : ℝ→Uᵃ := fun t _↦2*t
  let b : ℝ→Uᵃ := fun t _↦4*t
  have ha : Continuous a := continuous_pi (fun _↦continuous_const.mul continuous_id)
  have hb : Continuous b := continuous_pi (fun _↦continuous_const.mul continuous_id)
  have hA := actualStockCornerPeriodOne_add_of_sameAnchor (Icc (0:ℝ) 2) isPreconnected_Icc
    0 ⟨le_rfl,by norm_num⟩ a b w ha.continuousOn hb.continuousOn hw
    (by ext i; simp [a]) (by ext i; simp [b]) hz h
  have hE := congrArg (fun z:Uᵃ↦z (Sum.inl (0:I))) (hA (show (2:ℝ)∈Icc (0:ℝ) 2 from ⟨by norm_num,le_rfl⟩))
  change w 2 (Sum.inl (0:I))=4*2+2*2 at hE
  norm_num at hE
  exact hE

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "Fʸ" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local notation "Y" => ActualMixedMomentCoordinates J
local notation "pot" => actualStockCornerGeneratingPotential
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)

/-- Three genuine original saturated comparison windows, two
simultaneously collapsed slots, no separate gauge or composition
hypothesis. Read exact scalar and within derivative addition on
one common corner mapped to the literal original attained triple. -/
theorem raw_actualTwoCollapsedOriginalCommonAnchor_additive
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₀ e₀)
    (h₁:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₁ e₁)
    (h₂:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₂ e₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart Fʸ B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν)
    (x:X)
    (hx:A.nativeChart x∈actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart)
    (hxA:x∈A.nativeChart.source) (hZ:∀i:I,x.2.2 i=0) :
    let S : Finset I := Finset.univ
    let c := ν (A.nativeChart (1,0))
    let p := actualStockMixedMomentEncode S R c (ν (A.nativeChart x))
    ∃r>0,∃ε>0,∃a b w:Y S→Uᵃ,
      let K := actualGeneratingPotentialSubcorner S p r ε
      let U := ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart
      MapsTo (actualStockMixedMomentRead S R c) K U ∧
      EqOn w (fun u↦b u+a u) K ∧
      EqOn (pot S R p w) (fun u↦pot S R p b u+pot S R p a u) K ∧
      EqOn (fderivWithin ℝ (pot S R p w) K)
        (fun u↦fderivWithin ℝ (pot S R p b) K u+fderivWithin ℝ (pot S R p a) K u) K := by
  intro S c p
  obtain ⟨hU,g,hG⟩ := exists_actualRepeatedComparison_commonAnchorOriginalPotentials ψ η μ φ ζ ν hφ hν
    O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ B R hR H χ hMark A
  have hx' := (actualRepeatedComparison_tripleChartSource_iff ψ.action φ.action μ ν η.form ζ.form
    O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ A.nativeChart x).mpr ⟨hxA,hx⟩
  have hSpec := hG S x hx' (fun i↦⟨fun _↦hZ i,fun _↦Finset.mem_univ i⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,w,_,_,_,r,hr,ε,he,_,_,_,hC⟩ := hSpec
  obtain ⟨_,_,_,_,_,hMap,_,hLaw⟩ := hC
  rw [hU] at hMap
  exact ⟨r,hr,ε,he,a,b,w,hMap,hLaw.angles,hLaw.potentials,hLaw.derivatives⟩

#print axioms raw_actualPeriodPair_manyTurns_exactRealSum
#print axioms raw_actualTwoCollapsedOriginalCommonAnchor_additive
end RawActualRepeatedCommonAnchorPotential
