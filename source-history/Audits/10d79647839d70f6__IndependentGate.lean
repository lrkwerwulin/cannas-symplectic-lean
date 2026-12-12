import CannasHarness.Chapter30ActualOriginalTorusDHLocalPolynomial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Function Topology Manifold MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawActualOriginalPhysicalLocalDH
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "J" => Fin 2
local notation "Y" => J→ℝ
local notation "EA" => RealCoordinates (2*3)
local notation "IE" => 𝓘(ℝ,EA)
local notation "TD" => CircleProductModel J→L[ℝ]ℝ
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace EA M] [IsManifold IE ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The original rank-two, dimension-six theorem compares
the literal ambient Liouville pushforward with the actual
stock vector volume and a degree-one polynomial. The gate
supplies neither the coupling nor any volume factor. -/
theorem raw_actual_original_rank_two_physical_local_DH :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction (CircleProductModel J) (J→Circle) EA M)
      (w : SymplecticForm EA M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
      ∀ η : LiouvilleMeasure (n:=3) w,
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      ∀ a∈actualNativeRegularMomentValueSet (E:=EA) f,
        ∃ c>0,∃ P : MvPolynomial J ℝ,P.totalDegree≤1 ∧
          (∀ t∈ball a c,0≤MvPolynomial.eval t P) ∧
          ∀ T : Set Y,MeasurableSet T →
            (Measure.map f η.measure) (T∩ball a c)=
              ∫⁻ t in T∩ball a c,ENNReal.ofReal (MvPolynomial.eval t P) ∂volume := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper η
  dsimp only
  intro a ha
  obtain ⟨c,hc,P,hD,hW⟩ := actual_original_proper_book_torus_DH_local_polynomial ψ w μ hμ hSymp hProper η a ha
  refine ⟨c,hc,P,by simpa using hD,hW.1,?_⟩
  intro T hT
  have h := congrArg (fun ν : Measure Y => ν T) hW.2
  rw [Measure.restrict_apply hT,withDensity_apply _ hT,Measure.restrict_restrict hT] at h
  exact h

#print axioms raw_actual_original_rank_two_physical_local_DH
end CannasHarness.Smooth.Ch30BookCircle.RawActualOriginalPhysicalLocalDH
