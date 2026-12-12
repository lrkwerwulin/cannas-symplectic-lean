import CannasHarness.Chapter30ActualCompactFixedLiouvilleNull
import CannasHarness.Chapter30ActualDHFromCriticalNull
import CannasHarness.Chapter27NativeCriticalFixedCircle
import CannasHarness.Chapter30ActualBookCirclePeriodOne

/-! Whole-measure absolute continuity for the genuine nontrivial
circle moment on a connected original manifold, including its
critical fibres. Finite stabilizers may be present. No polynomial
or symplectic reduction is invoked in the proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27MorseFixed Ch27GeneralConvexity

variable {n : ℕ} {M : Type}
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]

omit [BorelSpace M] in
/-- Actual critical points are precisely the simultaneous fixed
locus, and that very set has original Liouville measure zero. -/
theorem actual_one_dimensional_moment_critical_source_null
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D=1) (X : D) (hX : X≠0)
    (hMove : ∃ (p : M) (g : G), ψ.action g p≠p) :
    η.measure {p | mfderiv IE IR (fun q => μ q X) p=0}=0 := by
  have hSet : {p | mfderiv IE IR (fun q => μ q X) p=0}=originalFixedSet ψ := by
    ext p
    exact one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p
  rw [hSet]
  exact actual_compact_nontrivial_fixed_liouville_null ψ w η hMove

/-- The entire original scalar moment pushforward, including values
which have both regular and critical points, is absolutely continuous. -/
theorem actual_nontrivial_one_dimensional_moment_DH_absolutelyContinuous
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D=1) (X : D) (hX : X≠0)
    (hMove : ∃ (p : M) (g : G), ψ.action g p≠p) :
    duistermaatHeckmanMeasure η (fun p => μ p X) ≪ (volume : Measure ℝ) := by
  have hXeval : ContDiff ℝ ∞ (fun L : D→L[ℝ]ℝ => L X) :=
    (ContinuousLinearMap.apply ℝ ℝ X).contDiff
  exact actual_book_DH_absolutelyContinuous_of_critical_source_null w η _ 
    (hXeval.contMDiff.comp hμ.smooth)
    (actual_one_dimensional_moment_critical_source_null ψ w η μ hμ hdim X hX hMove)

/-- Literal book period-one scalar, on the actual stock circle and
its original manifold. Global effectivity supplies the moved point. -/
theorem actual_effective_book_circle_DH_absolutelyContinuous
    (ψ : SmoothAction StockCircleModel Circle E M)
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (μ : M→StockCircleModel→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : Circle, (∀ p : M, ψ.action g p=p) → g=1) :
    duistermaatHeckmanMeasure η (fun p => μ p actualBookCircleGenerator) ≪
      (volume : Measure ℝ) := by
  apply actual_nontrivial_one_dimensional_moment_DH_absolutelyContinuous ψ w η μ hμ
    (by simp [StockCircleModel]) actualBookCircleGenerator actual_book_circle_generator_ne_zero
  by_contra h
  push Not at h
  exact Circle.neg_ne_self (1 : Circle) (hEff (-1) (fun p => h p (-1)))

#print axioms actual_one_dimensional_moment_critical_source_null
#print axioms actual_nontrivial_one_dimensional_moment_DH_absolutelyContinuous
#print axioms actual_effective_book_circle_DH_absolutelyContinuous
end CannasHarness.Smooth.Ch30BookCircle
