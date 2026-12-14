import CannasHarness.Chapter25ActualHopfNativeLatitudeTransgression

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeLatitudeTransgressionRaw
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeLatitudeTransgression
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] bookRoundSphereChartedSpace actualHopfRadianGroupChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawOriginalEquatorialCapValues (t : ℝ) :
    actualHopfLatitudePoint 1 t = equatorialPoint t ∧
    let b := actualHopfLatitudeOverlap 1 (by norm_num) t
    let v := mfderiv IR IB (actualHopfLatitudeOverlap 1 (by norm_num)) t (1 : ℝ)
    actualHopfCapPotential 0 (actualHopfOverlapRight 1 0 b)
      (mfderiv IB IB (actualHopfOverlapRight 1 0) b v) = (-1/2 : ℝ) ∧
    actualHopfCapPotential 1 (actualHopfOverlapLeft 1 0 b)
      (mfderiv IB IB (actualHopfOverlapLeft 1 0) b v) = (1/2 : ℝ) ∧
    actualHopfRadianAngular (actualHopfOverlapRadianPhase 1 0 b)
      (mfderiv IB IR (actualHopfOverlapRadianPhase 1 0) b v) = 1 := by
  refine ⟨actualHopfLatitude_one_is_equator t,?_⟩
  have h := actualHopfLatitude_gauge_coefficients 1 (by norm_num) t
  norm_num [latitudeNorthCoeff,latitudeSouthCoeff] at h ⊢
  exact h

theorem rawOriginalLatitudePrimitiveDerivative (r t : ℝ) :
    HasDerivAt latitudeNorthCoeff
      (actualHopfBaseCurvature (actualHopfLatitudePoint r t)
        (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t)) r ∧
    HasDerivAt latitudeSouthCoeff
      (actualHopfBaseCurvature (actualHopfLatitudePoint r t)
        (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t)) r :=
  actualHopfLatitude_radial_transgression r t

#print axioms rawOriginalEquatorialCapValues
#print axioms rawOriginalLatitudePrimitiveDerivative
end CannasHarness.Chapter25ActualHopfNativeLatitudeTransgressionRaw
