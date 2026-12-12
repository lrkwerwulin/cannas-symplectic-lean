import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Module.Projective
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function LinearMap Module
namespace CannasHarness.Chapter28SaturatedIntegralPeriodSplit

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

/-- The actual saturated sublattice condition: an integer multiple
lies in N only if the original vector does (for nonzero integer). -/
def periodSaturated (N : Submodule R E) : Prop :=
  ∀ (k : R),k≠0→∀x : E,k•x∈N→x∈N

variable [IsDomain R]

/-- Actual quotient torsion-freeness follows from saturated membership
on the integer ambient lattice, not from a real span heuristic. -/
theorem periodQuotient_torsionFree (N : Submodule R E) (hN : periodSaturated N) :
    Module.IsTorsionFree R (E⧸N) := by
  constructor
  intro k hk x y hxy
  obtain ⟨u,rfl⟩ := N.mkQ_surjective x
  obtain ⟨v,rfl⟩ := N.mkQ_surjective y
  change k•N.mkQ u=k•N.mkQ v at hxy
  have h : N.mkQ (k•(u-v))=0 := by
    rw [map_smul,map_sub,smul_sub,hxy,sub_self]
  have hk0 : k≠0 := isRegular_iff_ne_zero.mp hk
  have hm : k•(u-v)∈N := by
    rw [←Submodule.ker_mkQ N]
    exact LinearMap.mem_ker.mpr h
  have hz : N.mkQ (u-v)=0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ N]
    exact hN k hk0 _ hm
  rwa [map_sub,sub_eq_zero] at hz

variable [Module.Finite R E] [IsPrincipalIdealRing R]

/-- The true finite free integer quotient of a saturated period
sublattice; projectivity produces a split of its literal quotient map. -/
theorem periodQuotient_exists_split (N : Submodule R E) (hN : periodSaturated N) :
    ∃ s : (E⧸N)→ₗ[R]E, N.mkQ.comp s=LinearMap.id := by
  letI : Module.IsTorsionFree R (E⧸N) := periodQuotient_torsionFree N hN
  letI : Module.Finite R (E⧸N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  letI : Module.Free R (E⧸N) := Module.free_of_finite_type_torsion_free'
  exact N.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr N.mkQ_surjective)

end CannasHarness.Chapter28SaturatedIntegralPeriodSplit
