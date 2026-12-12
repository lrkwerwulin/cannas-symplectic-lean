import CannasHarness.Chapter28ActualMarkedSupportedMoserField

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualMarkedSupportedMoserField
open CannasHarness.Chapter28ActualMarkedQuadraticCutoff
open CannasHarness.Chapter28ActualMarkedSpacetimeRectangle
open CannasHarness.Chapter28ActualMarkedWholeGroupMoserSeed
open CannasHarness.Chapter28ActualMarkedNativeCutoff
open CannasHarness.Chapter28ActualMarkedCompactMoserExtension
open CannasHarness.Chapter28ActualMarkedSupportedMoserField

def rotation : Circle→*(ℂ≃L[ℝ]ℂ) := ContinuousLinearEquiv.smulLeft

abbrev Transverse := ℝ × ℂ

theorem raw_actual_rotation_native_cutoff :
    ∃b:Transverse→ℝ,ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b (0,0)=1 ∧ b (0,2)=0 ∧
      ∀z:ℂ,b (0,-z)=b (0,z) := by
  let F := (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm
  let Ψ := (ContinuousLinearEquiv.funUnique Unit ℝ ℂ).symm
  let U := Metric.ball (0:Transverse) 1
  have hχ (g:Circle) (w:ℂ) (i:Unit) : Ψ (rotation g w) i=(g:ℂ)*Ψ w i := rfl
  obtain ⟨b,V,K,hb,_,h0,hK,hKC,_,hKU,hSup,hOne,_,hInv⟩ := exists_actualMarkedQuadraticCutoff F Ψ
    rotation (fun g (_:Unit)↦g) hχ U Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  refine ⟨b,hb,hK.of_isClosed_subset isClosed_closure hSup,hOne (0,0) h0,?_,?_⟩
  · by_contra hh
    have hBad : (0,(2:ℂ))∈U := hKU (hSup (subset_closure hh))
    change dist ((0:ℝ),(2:ℂ)) 0<1 at hBad
    rw [dist_zero_right] at hBad
    change max ‖(0:ℝ)‖ ‖(2:ℂ)‖<1 at hBad
    norm_num at hBad
  · intro z
    have hh := (hInv (-(1:Circle)) (0,z)).2.2
    have hz : rotation (-(1:Circle)) z=-z := by change ((-(1:Circle):Circle):ℂ)*z=-z; simp
    rwa [hz] at hh

theorem raw_actual_full_unit_strip_cutoff_with_margin :
    ∃a:ℝ→ℝ,ContDiff ℝ ∞ a ∧ a 0=1 ∧ a 1=1 ∧ a (-1)=0 ∧ a 2=0 := by
  obtain ⟨a,K,ha,_,_,hKU,_,hOne,hOff⟩ := exists_actualMarkedTimeCutoff (1/4) (by norm_num) (by norm_num)
  refine ⟨a,ha,hOne 0 (by norm_num),hOne 1 (by norm_num),hOff (-1) ?_,hOff 2 ?_⟩
  · intro h
    have hh := (hKU h).1
    norm_num at hh
  · intro h
    have hh := (hKU h).2
    norm_num at hh

#print axioms actualMarkedCutoffEnergy_nonneg
#print axioms actualMarkedCutoffEnergy_zero
#print axioms actualMarkedCutoffEnergy_contDiff
#print axioms actualMarkedCutoffEnergy_controls_norm
#print axioms actualMarkedCutoffEnergy_preserved
#print axioms exists_actualMarkedQuadraticCutoff
#print axioms exists_actualMarkedSpacetimeRectangle
#print axioms exists_actualMarkedWholeGroupMoserSeed
#print axioms exists_actualMarkedTimeCutoff
#print axioms exists_actualMarkedNativeCutoff
#print axioms actualZeroClockSuspension_smoothOn
#print axioms actualMarkedCutoffMoserExtension
#print axioms exists_actualMarkedSupportedMoserField
#print axioms raw_actual_rotation_native_cutoff
#print axioms raw_actual_full_unit_strip_cutoff_with_margin

end RawActualMarkedSupportedMoserField
