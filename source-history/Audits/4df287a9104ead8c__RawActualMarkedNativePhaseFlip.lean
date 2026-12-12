import CannasHarness.Chapter28ActualMarkedNativePhaseFlip

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold
open CannasHarness.Chapter28ActualMarkedNativePhaseFlip
namespace RawActualMarkedNativePhaseFlip

abbrev K := Fin 2
def action (h:K→Circle) (z:K→ℂ) (i:K) : ℂ := (h i:ℂ)*z i

theorem actual_two_full_phases_simultaneously_flip :
    ∃h:K→Circle,(∀z:K→ℂ,action h z= -z) ∧ action h (fun _=>1)≠(fun _=>1) := by
  obtain ⟨h,hh⟩ := actualFullMarkedCharacters_has_simultaneous_negation
    (MulEquiv.refl (K→Circle)) action (ContinuousLinearEquiv.refl ℝ (K→ℂ)) (fun _ _ _↦rfl)
  refine ⟨h,hh,?_⟩
  intro he
  have hp := congrArg (fun z:K→ℂ↦z 0) ((hh (fun _=>1)).symm.trans he)
  change -(1:ℂ)=1 at hp
  exact neg_ne_self.mpr one_ne_zero hp

abbrev X := ℝ×(ℝ×ℝ)
local notation "I" => 𝓘(ℝ,X)
local instance charts : ChartedSpace X X := prodChartedSpace ℝ ℝ (ℝ×ℝ) (ℝ×ℝ)

theorem actual_noncentral_flip_jet :
    (mfderiv I I (actualMarkedFiberFlip (D:=ℝ) (L:=ℝ) (B:=ℝ) (S:=ℝ):X→X)
      (0,1,3):X→L[ℝ]X) (4,5,6)=(4,5,-6) :=
  actualMarkedFiberFlip_derivative (D:=ℝ) ((0,1,3):X) ((4,5,6):X)

end RawActualMarkedNativePhaseFlip

#print axioms CannasHarness.Chapter28ActualMarkedNativePhaseFlip.actualFullMarkedCharacters_has_simultaneous_negation
#print axioms CannasHarness.Chapter28ActualMarkedNativePhaseFlip.actualMarkedFiberFlip_derivative
#print axioms CannasHarness.Chapter28ActualMarkedNativePhaseFlip.actualMarkedChartTensor_of_antipodal_symmetry
#print axioms CannasHarness.Chapter28ActualMarkedNativePhaseFlip.actualMarkedChartTensor_of_original_full_character_symmetry
#print axioms RawActualMarkedNativePhaseFlip.actual_two_full_phases_simultaneously_flip
#print axioms RawActualMarkedNativePhaseFlip.actual_noncentral_flip_jet

