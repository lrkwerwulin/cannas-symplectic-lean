import CannasHarness.Chapter28ActualFaithfulFullMarkConnected
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Function
open scoped ContDiff Manifold
namespace RawActualFaithfulFullMarkConnected
open CannasHarness.Chapter28ActualFaithfulFullMarkConnected
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "T" => (Fin 2→Circle)
local notation "D" => CircleProductModel (Fin 2)
local notation "IT" => 𝓘(ℝ,D)
local instance rawAtlas : ChartedSpace D T := standardCircleProductChartedSpace (Fin 2)
local instance rawLie : LieGroup IT ∞ T := standardCircleProductLieGroup (Fin 2)
def rawInv : T→*T where
  toFun g := g⁻¹
  map_one' := inv_one
  map_mul' _ _ := mul_inv _ _
theorem raw_actual_two_coordinate_signed_phase_full : Surjective (fun g : T↦g⁻¹) := by
  apply actualFaithfulFullMark_surjective (MonoidHom.id T) rawInv injective_id inv_injective rfl
  have h : ContMDiff IT 𝓘(ℝ,Fin 2→ℂ) ∞ (fun a : T↦fun k↦(a⁻¹ k:ℂ)) :=
    (standardCircleProduct_complex_coe_contMDiff (Fin 2)).comp (contMDiff_inv IT ∞)
  exact contMDiff_pi_space.mp h
end RawActualFaithfulFullMarkConnected
#print axioms CannasHarness.Chapter28ActualFaithfulFullMarkConnected.actualFaithfulFullMark_surjective
#print axioms CannasHarness.Chapter28ActualFaithfulFullMarkConnected.actualFaithfulFullMark_connected
#print axioms RawActualFaithfulFullMarkConnected.raw_actual_two_coordinate_signed_phase_full
