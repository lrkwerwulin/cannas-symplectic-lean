import CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Metric Module MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval Manifold Topology
namespace RawActualOriginalCornerGeneratingPotential
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential

def rawTwiceCoordinateOneForm (x:ℝ) : ℝ [⋀^Fin 1]→L[ℝ]ℝ :=
  ofSubsingleton ℝ ℝ ℝ (0:Fin 1) ((2*x)•ContinuousLinearMap.id ℝ ℝ)

/-- The actual integral is x², fixing the degree-one coefficient,
and its real derivative on the closed interval is 2 at x=1. -/
theorem literalRadialPotential_squared_and_boundaryDerivative :
    (∀x:ℝ,actualClosedConvexRadialPotential rawTwiceCoordinateOneForm (0:ℝ) x=x^2) ∧
      HasDerivWithinAt (actualClosedConvexRadialPotential rawTwiceCoordinateOneForm (0:ℝ)) 2 (Icc 0 1) 1 := by
  have hVal (x:ℝ) : actualClosedConvexRadialPotential rawTwiceCoordinateOneForm (0:ℝ) x=x^2 := by
    have hEq : (fun t:ℝ↦actualClosedConvexPotentialIntegrand rawTwiceCoordinateOneForm 0 (x,t))=
        (fun t:ℝ↦(2*x*x)*t) := by
      funext t
      simp only [actualClosedConvexPotentialIntegrand,actualRadialOneFormCovector_apply,
        actualConvexRadialPoint,sub_zero,zero_add,smul_eq_mul,rawTwiceCoordinateOneForm]
      change (2*(t*x))*x=(2*x*x)*t
      ring
    rw [actualClosedConvexRadialPotential,hEq]
    have hC : Continuous (fun t:ℝ↦(x*t)^2) := (continuous_const.mul continuous_id).pow 2
    have hI : IntervalIntegrable (fun t:ℝ↦(2*x*x)*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hD (t:ℝ) : HasDerivAt (fun s:ℝ↦(x*s)^2) ((2*x*x)*t) t := by
      apply (((hasDerivAt_id t).const_mul x).pow 2).congr_deriv
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hC.continuousOn (fun t _↦hD t) hI]
    simp
  refine ⟨hVal,?_⟩
  have hEq : (actualClosedConvexRadialPotential rawTwiceCoordinateOneForm (0:ℝ))=(fun x:ℝ↦x^2) := funext hVal
  rw [hEq]
  change HasDerivWithinAt (id ^ (2:ℕ) : ℝ→ℝ) 2 (Icc 0 1) 1
  simpa using ((hasDerivAt_id (1:ℝ)).pow 2).hasDerivWithinAt (s:=Icc (0:ℝ) 1)

local notation "I" => Fin 4
local notation "J" => Fin 1
local notation "N" => Fin 5
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "S₀" => ({0,1,2}:Finset I)
local notation "Y" => ActualMixedMomentCoordinates J S₀
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- On a real three-wall original self-comparison, the actual scalar
has both centered normalizations and df has the stated *full*
physical pairing, including all boundary points of the closed region. -/
theorem actualOriginalThreeWallGeneratingPotential_derivative
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (hbη:∀q∈b.source,Form.pullback (b:M→M) η.form q=η.form q) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    let c := μ (A.nativeChart (1,0))
    let Yₘ := actualStockGaugePairMomentImage δ m
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:Yₘ→P),ActualStockMomentGaugeDescends δ m g k→
      ∀(x:X)(hx:x∈δ.source),x.2.2 0=0→x.2.2 1=0→x.2.2 2=0→x.2.2 3≠0→
      let p := actualStockMixedMomentEncode S₀ R c (m x)
      ∃r>0,∃ε>0,∃ℓ:Y→Uᵃ,
        let Q := actualGeneratingPotentialSubcorner S₀ p r ε
        let f := actualStockCornerGeneratingPotential S₀ R p ℓ
        f p=0 ∧ fderivWithin ℝ f Q p=0 ∧
        (∀u∈Q,∀v:Y,(fderivWithin ℝ f Q u) v=
          actualStockMixedMomentReadLinear S₀ R v (actualStockMarkedAngleTangent R (ℓ u))) ∧
        ∀y:actualStockGaugeOpen δ,actualStockMixedMomentEncode S₀ R c (m y.1)∈Q→
          b (A.nativeChart y.1)=ψ.action
            (actualStockOverlapPairMark B (k ⟨m x,mem_image_of_mem m hx⟩)*
              actualStockPeriodExp (actualStockMarkedAngleVector R (ℓ (actualStockMixedMomentEncode S₀ R c (m y.1)))))
            (A.nativeChart y.1) := by
  intro δ m c Yₘ g hg k hk x hx h₀ h₁ h₂ h₃ p
  have hMask (i:I) : i∈S₀↔x.2.2 i=0 := by
    have hMem₀ : (0:I)∈S₀ := by decide
    have hMem₁ : (1:I)∈S₀ := by decide
    have hMem₂ : (2:I)∈S₀ := by decide
    have hMem₃ : (3:I)∉S₀ := by decide
    fin_cases i
    · exact iff_of_true hMem₀ h₀
    · exact iff_of_true hMem₁ h₁
    · exact iff_of_true hMem₂ h₂
    · exact iff_of_false hMem₃ h₃
  obtain ⟨r,hr,ε,hε,ℓ,hData,hAction⟩ := actualOriginalSymplecticSelfComparison_cornerGeneratingPotential
    ψ η μ hψ hμ B R hR H χ hMark A b hb hbμ hbη g hg k hk S₀ x hx hMask
  obtain ⟨_,_,_,hCv,hInt,_,_,_,_,_,hf,hDf,hDer,hSlope,_⟩ := hData
  refine ⟨r,hr,ε,hε,ℓ,hf,hDf,?_,?_⟩
  · intro u hu v
    rw [(hDer u hu).fderivWithin (uniqueDiffOn_convex hCv hInt u hu),actualRadialOneFormCovector_apply]
    exact actualStockGaugeAngleFormOperator_apply S₀ R (ℓ u) ![v]
  · intro y hy
    exact (hAction y hy).trans (by rw [hSlope _ hy])

#print axioms literalRadialPotential_squared_and_boundaryDerivative
#print axioms actualOriginalThreeWallGeneratingPotential_derivative
end RawActualOriginalCornerGeneratingPotential
