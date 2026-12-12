import CannasHarness.Chapter30ActualDHPolynomialRepresentative
import CannasHarness.Chapter30ActualOriginalTorusDHRealDensity

/-! The actual effective proper Hamiltonian finite-torus
Duistermaat–Heckman theorem, using the original physical
Liouville and Euclidean dual normalization. The exact
hypotheses are stated explicitly: this is not an acceptance
of an ineffective action whose pushforward is singular. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Y" => I→ℝ
local notation "EA" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,EA)
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
variable [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Original theorem after imposing effective action, under
the actual conventional proper and connected-manifold
hypotheses. One nonnegative real Borel density works for
all Borel tests and is literally polynomial on every
connected open region of regular moment values. -/
theorem actual_effective_proper_book_torus_duistermaat_heckman :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G EA M) (w : SymplecticForm EA M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
    (∀ k : G,(∀ p : M,ψ.action k p=p)→k=1) →
      let η := actualBookNativeLiouvilleMeasure (m:=n) w
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      let ν := duistermaatHeckmanMeasure η f
      ∃ σ : Y→ℝ, Measurable σ ∧ (∀ x,0≤σ x) ∧
        ν=(volume : Measure Y).withDensity (fun x => ENNReal.ofReal (σ x)) ∧
        (∀ U : Set Y,MeasurableSet U → ν U=∫⁻ x in U,ENNReal.ofReal (σ x) ∂volume) ∧
        ∀ U : Set Y,IsOpen U → IsPreconnected U → U⊆actualNativeRegularMomentValueSet (E:=EA) f →
          ∃ P : MvPolynomial I ℝ,P.totalDegree≤n-Fintype.card I ∧
            EqOn σ (fun x => MvPolynomial.eval x P) U := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hSymp hProper hEff
  dsimp only
  let η := actualBookNativeLiouvilleMeasure (m:=n) w
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let ν := duistermaatHeckmanMeasure η f
  let R := actualNativeRegularMomentValueSet (E:=EA) f
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  have hfProper : IsProperMap f := actualBookTorusDualCoordinates.toHomeomorph.isProperMap.comp hProper
  have hR : IsOpen R := actual_native_regular_moment_values_isOpen_of_proper f hf hfProper
  obtain ⟨ρ,hρ,hPos,hν,_,_⟩ := actual_proper_effective_book_torus_DH_has_real_density ψ w μ hμ hProper hEff
  have hLocal (a : Y) (ha : a∈R) :
      ∃ V : Set Y,IsOpen V ∧ a∈V ∧ V⊆R ∧
        ∃ P : MvPolynomial I ℝ,P.totalDegree≤n-Fintype.card I ∧ BookNativeVectorDHOnWindow ν V P := by
    obtain ⟨c,hc,P,hD,hw⟩ := actual_original_proper_book_torus_DH_local_polynomial ψ w μ hμ hSymp hProper η a ha
    let C := ball a c∩R
    have hC : IsOpen C := isOpen_ball.inter hR
    exact ⟨C,hC,⟨mem_ball_self hc,ha⟩,inter_subset_right,P,hD,
      book_native_vector_DH_on_window_restrict ν (ball a c) C P hC.measurableSet inter_subset_left hw⟩
  obtain ⟨σ,hσ,hσp,hEQ,hPolynomial⟩ :=
    actual_book_native_vector_DH_real_polynomial_representative ν ρ hρ hPos hν R hR (n-Fintype.card I) hLocal
  refine ⟨σ,hσ,hσp,hEQ,?_,hPolynomial⟩
  intro U hU
  change ν U=_
  rw [hEQ,withDensity_apply _ hU]

#print axioms actual_effective_proper_book_torus_duistermaat_heckman
end CannasHarness.Smooth.Ch30BookCircle
