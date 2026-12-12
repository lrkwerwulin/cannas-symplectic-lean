import CannasHarness.Chapter28ActualLocalMaximumConnectedMoment
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Topology Filter
namespace RawActualLocalMaximumConnectedMoment
open CannasHarness.Chapter28ActualLocalMaximumConnectedMoment

theorem raw_actual_connected_unit_interval_height_global :
    ∀ x : Set.Icc (0:ℝ) 1, (x:ℝ)≤(⟨1,by norm_num⟩:Set.Icc (0:ℝ) 1).val := by
  let p : Set.Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
  have hp : IsLocalMax (Subtype.val : Set.Icc (0:ℝ) 1→ℝ) p :=
    Eventually.of_forall (fun x↦x.property.2)
  letI : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact actual_local_maximum_global_of_upper_profile Subtype.val continuous_subtype_val p hp
    (fun q hq↦(show q=p from Subtype.ext hq) ▸ Iff.rfl)

end RawActualLocalMaximumConnectedMoment
#print axioms CannasHarness.Chapter28ActualLocalMaximumConnectedMoment.actual_local_maximum_locus_closed
#print axioms CannasHarness.Chapter28ActualLocalMaximumConnectedMoment.actual_local_maximum_global_of_preconnected_fiber
#print axioms CannasHarness.Chapter28ActualLocalMaximumConnectedMoment.actual_local_maximum_global_of_upper_profile
#print axioms RawActualLocalMaximumConnectedMoment.raw_actual_connected_unit_interval_height_global
