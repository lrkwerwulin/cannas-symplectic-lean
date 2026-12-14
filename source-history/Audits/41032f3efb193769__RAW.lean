import CannasHarness.Chapter30ActualMovingKernelRank
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Cannas.ActualMovingKernel.RankRaw

universe v

open Set

section Literal

variable {X : Type*} [TopologicalSpace X] {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (P : X → E →L[ℝ] E) (U : Set X)
  (hP : ContinuousOn P U) (hI : ∀ z ∈ U, P z * P z = P z)

example (x a : X) (ha : a ∈ U) (hx : x ∈ U)
    (hu : IsUnit (P x * P a + (1 - P x) * (1 - P a))) :
    Module.rank ℝ (P x).ker = Module.rank ℝ (P a).ker :=
  kernelRank_same_window P U a ha hI ⟨hx, hu⟩

example : IsLocallyConstant (fun z : U => Module.rank ℝ (P z.1).ker) :=
  kernelRank_isLocallyConstant P U hP hI

example (r : Cardinal.{v}) : IsClopen {z : U | Module.rank ℝ (P z.1).ker = r} :=
  kernelRank_stratum_isClopen P U hP hI r

example (x a : U) (hx : x ∈ connectedComponent a) :
    Module.rank ℝ (P x.1).ker = Module.rank ℝ (P a.1).ker :=
  kernelRank_eq_on_component P U hP hI hx

example : IsLocallyConstant (fun z : U => Module.finrank ℝ (P z.1).ker) :=
  kernelFinrank_isLocallyConstant P U hP hI

example (x a : U) (hx : x ∈ connectedComponent a) :
    Module.finrank ℝ (P x.1).ker = Module.finrank ℝ (P a.1).ker :=
  kernelFinrank_eq_on_component P U hP hI hx

end Literal

section DistinctComponents

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private noncomputable def switchP (b : Bool) : ℝ →L[ℝ] ℝ :=
  if b then 0 else 1

private theorem switch_idem (b : Bool) : switchP b * switchP b = switchP b := by
  cases b <;> simp [switchP]

private theorem switch_finrank_true : Module.finrank ℝ (switchP true).ker = 1 := by
  have h : (switchP true).ker = ⊤ := by
    change LinearMap.ker (0 : ℝ →ₗ[ℝ] ℝ) = ⊤
    exact LinearMap.ker_zero
  rw [h, finrank_top, CommSemiring.finrank_self]

private theorem switch_finrank_false : Module.finrank ℝ (switchP false).ker = 0 := by
  have h : (switchP false).ker = ⊥ := by
    change LinearMap.ker (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = ⊥
    exact LinearMap.ker_id
  rw [h, finrank_bot]

example : IsLocallyConstant (fun b : (Set.univ : Set Bool) =>
    Module.finrank ℝ (switchP b.1).ker) :=
  kernelFinrank_isLocallyConstant switchP Set.univ
    (continuous_of_discreteTopology : Continuous switchP).continuousOn (fun b _ => switch_idem b)

example : Module.finrank ℝ (switchP true).ker = 1 ∧
    Module.finrank ℝ (switchP false).ker = 0 ∧
    Module.finrank ℝ (switchP true).ker ≠ Module.finrank ℝ (switchP false).ker :=
  ⟨switch_finrank_true, switch_finrank_false, by
    simp [switch_finrank_true, switch_finrank_false]⟩

end DistinctComponents

#print axioms kernelRank_same_window
#print axioms kernelRank_isLocallyConstant
#print axioms kernelRank_stratum_isClopen
#print axioms kernelRank_eq_on_component
#print axioms kernelFinrank_isLocallyConstant
#print axioms kernelFinrank_eq_on_component
#print axioms switch_finrank_true
#print axioms switch_finrank_false

end Cannas.ActualMovingKernel.RankRaw
