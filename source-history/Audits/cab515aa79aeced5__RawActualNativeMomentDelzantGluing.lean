import CannasHarness.Chapter29ActualNativeMomentDelzantGluing
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
namespace RawActualNativeMomentDelzantGluing
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualBookNativeCoordinateRead

theorem raw_actual_rank_two_both_marked_slots_determine_native_covector
    (u v : CircleProductModel (Fin 2)→L[ℝ]ℝ)
    (h0 : actualBookNativeCoordinateRead 2 u 0=actualBookNativeCoordinateRead 2 v 0)
    (h1 : actualBookNativeCoordinateRead 2 u 1=actualBookNativeCoordinateRead 2 v 1) :
    u=v := by
  apply (actualBookNativeCoordinateRead 2).injective
  funext i
  fin_cases i
  · exact h0
  · exact h1

end RawActualNativeMomentDelzantGluing
#print axioms CannasHarness.Chapter29ActualNativeMomentDelzantGluing.actualNativeMarkedMomentFiber_preconnected
#print axioms CannasHarness.Chapter29ActualNativeMomentDelzantGluing.exists_actualNativeDelzantGlobal_of_original_orbitGerms
#print axioms RawActualNativeMomentDelzantGluing.raw_actual_rank_two_both_marked_slots_determine_native_covector
