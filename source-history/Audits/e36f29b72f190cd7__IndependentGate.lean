import CannasHarness.Chapter30ActualOriginalTorusDHConnectedPolynomial
import CannasHarness.Chapter30ActualEffectiveTorusDHTheorem

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
noncomputable section
open Set Function Topology Manifold MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawEffectiveOriginalTorusDH
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "J" => Fin 2
local notation "Y" => J→ℝ
local notation "EA" => RealCoordinates (2*3)
local notation "IE" => 𝓘(ℝ,EA)
local notation "TD" => CircleProductModel J→L[ℝ]ℝ
variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace EA M] [IsManifold IE ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- One actual original Borel density is a real bivariate
degree-one polynomial on EACH connected open regular region
of a genuine proper effective Hamiltonian two-torus. -/
theorem raw_original_rank_two_effective_piecewise_polynomial :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction (CircleProductModel J) (J→Circle) EA M)
      (w : SymplecticForm EA M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
      (∀ g : J→Circle,(∀ p : M,ψ.action g p=p)→g=1) →
      let η := actualBookNativeLiouvilleMeasure (m:=3) w
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      let ν := duistermaatHeckmanMeasure η f
      ∃ σ : Y→ℝ,Measurable σ ∧ (∀ x,0≤σ x) ∧
        (∀ T : Set Y,MeasurableSet T → ν T=∫⁻ x in T,ENNReal.ofReal (σ x) ∂volume) ∧
        ∀ U : Set Y,IsOpen U → IsPreconnected U → U⊆actualNativeRegularMomentValueSet (E:=EA) f →
          ∃ P : MvPolynomial J ℝ,P.totalDegree≤1 ∧ EqOn σ (fun x => MvPolynomial.eval x P) U := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hS hPr hEff
  dsimp only
  obtain ⟨σ,hσ,hPos,_,hB,hRegion⟩ := actual_effective_proper_book_torus_duistermaat_heckman ψ w μ hμ hS hPr hEff
  refine ⟨σ,hσ,hPos,hB,?_⟩
  intro U hU hCon hSub
  obtain ⟨P,hP,hEq⟩ := hRegion U hU hCon hSub
  exact ⟨P,by simpa using hP,hEq⟩

omit [ConnectedSpace M] [SecondCountableTopology M] in
/-- The local polynomial does not require effective action:
a genuine connected regular region has the actual exact
restricted physical density even without that hypothesis. -/
theorem raw_original_rank_two_connected_regular_band :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction (CircleProductModel J) (J→Circle) EA M)
      (w : SymplecticForm EA M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
      ∀ η : LiouvilleMeasure (n:=3) w,
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      ∀ U : Set Y,IsOpen U → IsPreconnected U → U⊆actualNativeRegularMomentValueSet (E:=EA) f →
        ∃ P : MvPolynomial J ℝ,P.totalDegree≤1 ∧
          BookNativeVectorDHOnWindow (Measure.map f η.measure) U P := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hS hPr η
  dsimp only
  intro U hU hCon hSub
  obtain ⟨P,hP,hEq⟩ := actual_original_proper_book_torus_DH_connected_open_regular_polynomial
    ψ w μ hμ hS hPr η U hU hCon hSub
  exact ⟨P,by simpa using hP,hEq⟩

#print axioms raw_original_rank_two_effective_piecewise_polynomial
#print axioms raw_original_rank_two_connected_regular_band
end CannasHarness.Smooth.Ch30BookCircle.RawEffectiveOriginalTorusDH
