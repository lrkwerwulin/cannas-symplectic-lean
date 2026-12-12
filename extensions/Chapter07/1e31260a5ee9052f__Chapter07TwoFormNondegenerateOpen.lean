import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radicalZero (A : E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ u : E,(∀ v : E,A ![u,v]=0) → u=0

theorem radicalZero_iff_curry_injective (A : E [⋀^Fin 2]→L[ℝ] ℝ) :
    radicalZero A ↔ Function.Injective A.curryLeft := by
  constructor
  · intro h u v huv
    have hz : A.curryLeft (u-v)=0 := by rw [map_sub,huv,sub_self]
    apply sub_eq_zero.mp
    apply h (u-v)
    intro w
    exact congrArg (fun α : E [⋀^Fin 1]→L[ℝ]ℝ=>α ![w]) hz
  · intro h u hu
    have hz : A.curryLeft u=0 := by
      ext vs
      have hv : vs=![vs 0] := by funext i; fin_cases i; rfl
      rw [hv]
      exact hu (vs 0)
    apply h
    rw [map_zero]
    exact hz

/-- A fixed actual tangent/covector equivalence identifies contraction
with a square operator. It supplies no nondegeneracy of the varying A. -/
def normalizedContraction (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ))
    (A : E [⋀^Fin 2]→L[ℝ]ℝ) : E→L[ℝ]E :=
  e.symm.toContinuousLinearMap.comp A.curryLeft

theorem normalized_continuous (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ)) :
    Continuous (normalizedContraction e) := by
  exact continuous_const.clm_comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).continuous

theorem normalized_unit_iff [FiniteDimensional ℝ E]
    (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ)) (A : E [⋀^Fin 2]→L[ℝ]ℝ) :
    IsUnit (normalizedContraction e A) ↔ radicalZero A := by
  rw [radicalZero_iff_curry_injective,ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro h u v huv
    exact h.1 (congrArg e.symm huv)
  · intro h
    have hinj : Function.Injective (normalizedContraction e A) := by
      intro u v huv
      exact h (e.symm.injective huv)
    exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

/-- Nondegeneracy is genuinely OPEN in the finite-dimensional native
two-form coefficient space, including zero dimension. No determinant
or inverse-neighborhood witness is assumed. -/
theorem radicalZero_isOpen [FiniteDimensional ℝ E]
    (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ)) :
    IsOpen {A : E [⋀^Fin 2]→L[ℝ]ℝ | radicalZero A} := by
  have hs : {A : E [⋀^Fin 2]→L[ℝ]ℝ | radicalZero A}=
      normalizedContraction e⁻¹' {L : E→L[ℝ]E | IsUnit L} := by
    ext A
    exact (normalized_unit_iff e A).symm
  rw [hs]
  exact Units.isOpen.preimage (normalized_continuous e)

#print axioms radicalZero_iff_curry_injective
#print axioms normalized_continuous
#print axioms normalized_unit_iff
#print axioms radicalZero_isOpen
end CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
