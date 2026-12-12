import CannasHarness.Chapter28HamiltonianRetractionFormZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The ACTUAL integral one-form candidate along the native associated
radial homotopy, with orbit-relative vanishing and exact native vertical
annihilation/descent. The equation d alpha = beta is NOT asserted here;
it still needs the genuine noninvertible cylinder homotopy calculation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28ActualRelativeHomotopyCandidate
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualFiberContraction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- True native temporal differential, not a chosen radial generator. -/
def radialVelocity (t : ℝ) (q : TubeQuotient T) : E := by
  letI := tubeChartedSpace T
  exact (mfderiv 𝓘(ℝ,ℝ) I (fun s : ℝ ↦ radialMap T s q) t : ℝ →L[ℝ] E) (1 : ℝ)

def radialSpatialDifferential (t : ℝ) (q : TubeQuotient T) : E →L[ℝ] E := by
  letI := tubeChartedSpace T
  exact mfderiv I I (radialMap T t) q

/-- The actual contraction integrand: i_(d_t H) beta composed with d_q H. -/
def relativeIntegrand (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) (t : ℝ) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ((beta (radialMap T t q)).curryLeft (radialVelocity T t q)).compContinuousLinearMap
    (radialSpatialDifferential T t q)

/-- A concrete native one-form CANDIDATE. Smoothness and the de Rham
primitive equation are deliberately not assumed or claimed at this stage. -/
def relativeCandidate (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, relativeIntegrand T beta q t

/-- Actual temporal velocity is identically zero on the entire original orbit. -/
theorem radialVelocity_zero_on_orbit (t : ℝ) (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) :
    radialVelocity T t q = 0 := by
  letI := tubeChartedSpace T
  obtain ⟨g,rfl⟩ := hq
  have hc : (fun s : ℝ ↦ radialMap T s (tubeProjection T (g,⟨0,T.normal_zero⟩))) =
      (fun _ : ℝ ↦ tubeProjection T (g,⟨0,T.normal_zero⟩)) := funext (fun s ↦ radialMap_fixes_orbit T s g)
  unfold radialVelocity
  rw [hc,mfderiv_const]
  rfl

/-- No assumed relative vanishing: the literal integrand vanishes on
original-orbit points because the actual time velocity does. -/
theorem relativeIntegrand_zero_on_orbit
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) (t : ℝ) :
    relativeIntegrand T beta q t = 0 := by
  unfold relativeIntegrand
  rw [radialVelocity_zero_on_orbit T t q hq,map_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The ACTUAL integral candidate is orbit-relative; no primitive or
orbit-vanishing witness was supplied. -/
theorem relativeCandidate_zero_on_orbit
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) : relativeCandidate T beta q = 0 := by
  unfold relativeCandidate
  simp only [relativeIntegrand_zero_on_orbit T beta q hq,intervalIntegral.integral_zero]

/-- Literal native lift through the ACTUAL projection, with the product
model retained, rather than an assumed H-basic abstract form. -/
def liftedCandidate (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z : G × normalOpen T) : (D × N) [⋀^Fin 1]→L[ℝ] ℝ := by
  letI := tubeChartedSpace T
  exact (relativeCandidate T beta (tubeProjection T z)).compContinuousLinearMap
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z)

/-- Actual native vertical tangent vectors are annihilated by this lift. -/
theorem liftedCandidate_horizontal
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ) (z : G × normalOpen T) (a : D × N)
    (ha : letI := tubeChartedSpace T
      mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z a = 0) :
    liftedCandidate T beta z ![a] = 0 := by
  letI := tubeChartedSpace T
  unfold liftedCandidate
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (relativeCandidate T beta (tubeProjection T z)).map_coord_zero (0 : Fin 1) ha

/-- Exact descent of the lifted one-tensor: equal native projected
points and tangent vectors have equal values, not merely same H orbit. -/
theorem liftedCandidate_descends
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z w : G × normalOpen T) (a b : D × N)
    (hq : tubeProjection T z = tubeProjection T w)
    (hv : letI := tubeChartedSpace T
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E) a =
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) w : (D × N) →L[ℝ] E) b) :
    liftedCandidate T beta z ![a] = liftedCandidate T beta w ![b] := by
  letI := tubeChartedSpace T
  unfold liftedCandidate
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let A : (D × N) →L[ℝ] E := mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z
  let B : (D × N) →L[ℝ] E := mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) w
  have he : A ∘ ![a] = B ∘ ![b] := by
    funext i
    fin_cases i
    exact hv
  change (relativeCandidate T beta (tubeProjection T z)) (A ∘ ![a]) =
    (relativeCandidate T beta (tubeProjection T w)) (B ∘ ![b])
  exact (congrArg (relativeCandidate T beta (tubeProjection T z)) he).trans
    (congrArg (fun q ↦ (relativeCandidate T beta q) (B ∘ ![b])) hq)

end CannasHarness.Chapter28ActualRelativeHomotopyCandidate
