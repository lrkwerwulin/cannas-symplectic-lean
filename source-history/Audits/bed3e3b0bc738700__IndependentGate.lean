import CannasHarness.Chapter30ActualDHRegularAbsoluteContinuity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawRegularAC

local notation "P" => RealCoordinates (2*1)
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- In the actual original real plane, every nonzero continuous
real linear functional yields a genuine absolutely continuous
pushforward of the original Liouville measure. No torus,
free quotient or regularity witness imported for the map. -/
theorem raw_actual_plane_linear_scalar_DH_absolutelyContinuous
    (w : SymplecticForm P P) (η : LiouvilleMeasure (n:=1) w)
    (D : P→L[ℝ]ℝ) (hD : D≠0) :
    duistermaatHeckmanMeasure η D ≪ (volume : Measure ℝ) := by
  have hd (p : P) : mfderiv IP IR D p≠0 := by
    rw [mfderiv_eq_fderiv,D.fderiv]
    exact hD
  have h := actual_book_DH_absolutelyContinuous_on_regular_region (n:=1) w η D
    D.contDiff.contMDiff univ MeasurableSet.univ (fun p _ => hd p)
  simpa only [Measure.restrict_univ] using h

#print axioms raw_actual_plane_linear_scalar_DH_absolutelyContinuous
end CannasHarness.Smooth.Ch30BookCircle.RawRegularAC
