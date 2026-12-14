import CannasHarness.Chapter13ActualS6NativeInclusionDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Chapter13ActualSixSphere
namespace RawCannas13ActualS6NativeStereo

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace
local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "IE7" => 𝓘(ℝ,E7)
local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

theorem actual_original_six_sphere_atlas_and_rank :
    Module.finrank ℝ ActualS6Model = 6 ∧
      IsManifold IS6 ∞ (Metric.sphere (0 : E7) 1) :=
  ⟨actual_s6_chart_model_rank, actual_s6_stereo_isManifold⟩

theorem actual_original_six_sphere_pole_domain (a : ℝ) (ha : a^2 = 1) :
    (actualS6Stereo a ha).source = {actualS6SignedPole (-a) (by rwa [neg_sq])}ᶜ ∧
    (actualS6Stereo a ha).target = Set.univ :=
  ⟨actual_s6_stereo_source a ha, actual_s6_stereo_target a ha⟩

theorem actual_original_six_sphere_inversion (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    let P := (actualS6Stereo s hs).symm.trans (actualS6Stereo (-s) ht)
    P.source = ({0}ᶜ : Set ActualS6Model) ∧
    ∀ v : ActualS6Model, v ≠ 0 → P v = (4 / actualS6ChartQ v) • v :=
  ⟨actual_s6_stereo_opposite_source s hs ht, actual_s6_stereo_opposite_transition s hs ht⟩

theorem actual_original_six_sphere_smooth_inclusion :
    ContMDiff IS6 IE7 ∞ (Subtype.val : Metric.sphere (0 : E7) 1 → E7) :=
  actual_s6_native_inclusion_smooth

theorem actual_original_six_sphere_inclusion_exact_derivative (x : Metric.sphere (0 : E7) 1) :
    let D := mfderiv IS6 IE7 (Subtype.val : ActualS6 → E7) x
    Function.Injective D ∧ D.toLinearMap.range =
      (fderiv ℝ (fun y : E7 => ‖y‖^2) (x : E7)).toLinearMap.ker :=
  actual_s6_native_inclusion_deriv_image x

#print axioms actual_original_six_sphere_atlas_and_rank
#print axioms actual_original_six_sphere_pole_domain
#print axioms actual_original_six_sphere_inversion
#print axioms actual_original_six_sphere_smooth_inclusion
#print axioms actual_original_six_sphere_inclusion_exact_derivative
end RawCannas13ActualS6NativeStereo
