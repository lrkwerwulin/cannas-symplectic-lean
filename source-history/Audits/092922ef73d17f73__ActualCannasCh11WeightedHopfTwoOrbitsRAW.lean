import CannasHarness.Chapter11WeightedHopfIrrationalExample
import CannasHarness.Chapter11WeightedHopfActualStereoExterior
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch11WeightedHopf.Literal
open Ch11OriginalHopfPositive Ch11WeightedHopf Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff

theorem raw_weighted_same_original_contact_value (a b : ℝ) (p : ActualUnitSphere) (v : Ambient) :
    weightedContactValue a b p v = originalContactValue p v /
      (a*((p.1 0)^2+(p.1 1)^2)+b*((p.1 2)^2+(p.1 3)^2)) :=
  weighted_contact_value_exact a b p v

theorem raw_weighted_reeb_chart_exact {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (s : ℝ) (hs : s^2=1) (x : X3) :
    ContDiff ℝ ∞ (weightedStereoCov a b s) ∧
    ∃ r u v : X3,
      fderiv ℝ (actualStereoFromAmbient s) x r = weightedReebField a b (actualStereoFrom s hs x) ∧
      weightedStereoCov a b s x r = 1 ∧
      weightedStereoCov a b s x u = 0 ∧ weightedStereoCov a b s x v = 0 ∧
      0 < actualCoordinateExterior (weightedStereoCov a b s) x ![u,v] ∧
      ∀ w : X3, actualCoordinateExterior (weightedStereoCov a b s) x ![r,w]=0 :=
  ⟨weighted_stereo_cov_smooth ha hb s hs,weighted_stereo_actual_contact_and_reeb ha hb s hs x⟩

theorem raw_weighted_contact_reeb_complete (a b : ℝ) (p : ActualUnitSphere) :
    weightedFlow a b 0 p = p ∧
      (∀ t s : ℝ, weightedFlow a b (t+s) p = weightedFlow a b t (weightedFlow a b s p)) ∧
      ∀ t : ℝ, HasDerivAt (fun u => (weightedFlow a b u p).1)
        (weightedReebField a b (weightedFlow a b t p)) t :=
  ⟨weighted_flow_zero a b p,fun t s => weighted_flow_add a b t s p,
    fun t => weighted_flow_has_actual_reeb_speed a b p t⟩

theorem raw_every_actual_weighted_reeb_curve_is_the_flow (a b : ℝ)
    (γ : ℝ → ActualUnitSphere)
    (hγ : ∀ t : ℝ, HasDerivAt (fun s => (γ s).1) (weightedReebField a b (γ t)) t) :
    ∀ t : ℝ, γ t=weightedFlow a b t (γ 0) :=
  weighted_every_actual_reeb_curve_is_the_formula a b γ hγ

theorem raw_sqrt_two_real_periodic_locus (p : ActualUnitSphere) :
    (∃ T : ℝ, 0<T ∧ weightedFlow (Real.sqrt 2) 1 T p=p) ↔
      (p.1 0=0 ∧ p.1 1=0) ∨ (p.1 2=0 ∧ p.1 3=0) :=
  weighted_sqrt_two_closed_orbits_exact_points p

theorem raw_sqrt_two_two_closed_orbit_images :
    {S : Set ActualUnitSphere | ∃ p : ActualUnitSphere,
      (∃ T : ℝ, 0<T ∧ weightedFlow (Real.sqrt 2) 1 T p=p) ∧
        (range fun t : ℝ => weightedFlow (Real.sqrt 2) 1 t p)=S}
      = {weightedFirstAxis,weightedSecondAxis} :=
  weighted_sqrt_two_exactly_two_closed_orbit_images

theorem raw_hopf_every_radius_has_a_two_orbit_model (ε : ℝ) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ (∀ p : ActualUnitSphere,
      ‖weightedReebField a 1 p-originalHopfField p‖<ε) ∧
      {S : Set ActualUnitSphere | ∃ p : ActualUnitSphere,
        (∃ T : ℝ, 0<T ∧ weightedFlow a 1 T p=p) ∧
        (range fun t : ℝ => weightedFlow a 1 t p)=S}={weightedFirstAxis,weightedSecondAxis} :=
  weighted_arbitrarily_close_to_hopf_with_two_closed_orbit_images ε hε

#print axioms raw_weighted_same_original_contact_value
#print axioms raw_weighted_reeb_chart_exact
#print axioms raw_weighted_contact_reeb_complete
#print axioms raw_every_actual_weighted_reeb_curve_is_the_flow
#print axioms raw_sqrt_two_real_periodic_locus
#print axioms raw_sqrt_two_two_closed_orbit_images
#print axioms raw_hopf_every_radius_has_a_two_orbit_model
end CannasHarness.Smooth.Ch11WeightedHopf.Literal
