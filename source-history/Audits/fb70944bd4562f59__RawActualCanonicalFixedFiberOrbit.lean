import CannasHarness.Chapter29ActualCanonicalFixedFiberOrbit
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
namespace RawActualCanonicalFixedFiberOrbit
open CannasHarness.Chapter29IntegralBasisCircleMarking

/-- Literal two-circle phases lift through the complete real
coordinate stock exponential used in the fixed-fiber comparison. -/
theorem raw_actual_rank_two_fixed_phases_lift (t : Fin 2→Circle) :
    ∃ x y : ℝ,basedNativeCircleExp (Pi.basisFun ℝ (Fin 2)) 1 ![x,y]=t := by
  obtain ⟨z,hz⟩ := basedNativeCircleExp_surjective (Pi.basisFun ℝ (Fin 2)) 1 one_ne_zero t
  have h : ![z 0,z 1]=z := by
    funext i
    fin_cases i <;> rfl
  exact ⟨z 0,z 1,(congrArg (basedNativeCircleExp (Pi.basisFun ℝ (Fin 2)) 1) h).trans hz⟩

end RawActualCanonicalFixedFiberOrbit
#print axioms CannasHarness.Chapter29ActualCanonicalFixedFiberOrbit.actualCanonicalBookFixedMarked_fiber_iff
#print axioms RawActualCanonicalFixedFiberOrbit.raw_actual_rank_two_fixed_phases_lift
