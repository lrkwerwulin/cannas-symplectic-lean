import CannasHarness.Chapter17ActualKodairaThurstonLiteralSingularChains
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Actual free coefficient modules on the very same continuous
standard simplexes. The two signed boundary matrices are unchanged
and commute with the literal integral change of coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function

namespace CannasHarness.Ch17ActualKodairaThurston

section CoefficientQuotient

variable (S V : Type*) [CommRing S] [AddCommGroup V] [Module S V] (P : Submodule S V)

/-- An opaque name for the native quotient, keeping elaboration of
its inherited algebraic structures independent of the chain maps. -/
def KTCoeffModuleQuotient : Type _ := V ⧸ P

instance ktCoeffModuleQuotientGroup : AddCommGroup (KTCoeffModuleQuotient S V P) :=
  Submodule.Quotient.addCommGroup P

instance ktCoeffModuleQuotientModule : Module S (KTCoeffModuleQuotient S V P) :=
  Submodule.Quotient.module P

def ktCoeffModuleQuotientMk : V →ₗ[S] KTCoeffModuleQuotient S V P :=
  P.mkQ

theorem ktCoeffModuleQuotientMk_eq_zero (v : V) :
    ktCoeffModuleQuotientMk S V P v = 0 ↔ v ∈ P :=
  Submodule.Quotient.mk_eq_zero P

theorem ktCoeffModuleQuotientMk_surjective : Surjective (ktCoeffModuleQuotientMk S V P) :=
  P.mkQ_surjective

def ktCoeffModuleQuotientLift {E : Type*} [AddCommGroup E] [Module S E] (f : V →ₗ[S] E)
    (hf : P ≤ f.ker) : KTCoeffModuleQuotient S V P →ₗ[S] E :=
  Submodule.liftQ P f hf

theorem ktCoeffModuleQuotientMk_of_range {U : Type*} [AddCommGroup U] [Module S U]
    (f : U →ₗ[S] V) (u : U) :
    ktCoeffModuleQuotientMk S V f.range (f u) = 0 :=
  (ktCoeffModuleQuotientMk_eq_zero S V f.range (f u)).2 ⟨u,rfl⟩

end CoefficientQuotient

variable (R X : Type*) [CommRing R] [TopologicalSpace X]

abbrev KTSingularCoeffChain (n : ℕ) := KTSingularSimplex X n →₀ R

def ktSingularCoeffGen {n : ℕ} (smp : KTSingularSimplex X n) :
    KTSingularCoeffChain R X n :=
  Finsupp.single smp 1

def ktSingularChainToCoeff (n : ℕ) : KTSingularChain X n →+ KTSingularCoeffChain R X n :=
  FreeAbelianGroup.lift (ktSingularCoeffGen R X)

theorem ktSingularChainToCoeff_of {n : ℕ} (smp : KTSingularSimplex X n) :
    ktSingularChainToCoeff R X n (FreeAbelianGroup.of smp) = ktSingularCoeffGen R X smp :=
  FreeAbelianGroup.lift_apply_of _ _

def ktSingularCoeffDOne : KTSingularCoeffChain R X 1 →ₗ[R] KTSingularCoeffChain R X 0 :=
  Finsupp.linearCombination R fun smp =>
    ktSingularCoeffGen R X (ktSingularFace smp 0) - ktSingularCoeffGen R X (ktSingularFace smp 1)

def ktSingularCoeffDTwo : KTSingularCoeffChain R X 2 →ₗ[R] KTSingularCoeffChain R X 1 :=
  Finsupp.linearCombination R fun smp =>
    ktSingularCoeffGen R X (ktSingularFace smp 0) - ktSingularCoeffGen R X (ktSingularFace smp 1) +
      ktSingularCoeffGen R X (ktSingularFace smp 2)

theorem ktSingularCoeffDOne_generator (smp : KTSingularSimplex X 1) :
    ktSingularCoeffDOne R X (ktSingularCoeffGen R X smp) =
      ktSingularCoeffGen R X (ktSingularFace smp 0) - ktSingularCoeffGen R X (ktSingularFace smp 1) := by
  unfold ktSingularCoeffDOne ktSingularCoeffGen
  rw [Finsupp.linearCombination_single,one_smul]

theorem ktSingularCoeffDTwo_generator (smp : KTSingularSimplex X 2) :
    ktSingularCoeffDTwo R X (ktSingularCoeffGen R X smp) =
      ktSingularCoeffGen R X (ktSingularFace smp 0) - ktSingularCoeffGen R X (ktSingularFace smp 1) +
        ktSingularCoeffGen R X (ktSingularFace smp 2) := by
  unfold ktSingularCoeffDTwo ktSingularCoeffGen
  rw [Finsupp.linearCombination_single,one_smul]

theorem ktSingularCoeffDOne_commutes_with_integral (c : KTSingularChain X 1) :
    ktSingularCoeffDOne R X (ktSingularChainToCoeff R X 1 c) =
      ktSingularChainToCoeff R X 0 (ktSingularBoundaryOne X c) := by
  have h : (ktSingularCoeffDOne R X).toAddMonoidHom.comp (ktSingularChainToCoeff R X 1) =
      (ktSingularChainToCoeff R X 0).comp (ktSingularBoundaryOne X) := by
    apply FreeAbelianGroup.lift_ext
    intro smp
    change ktSingularCoeffDOne R X (ktSingularChainToCoeff R X 1 (FreeAbelianGroup.of smp)) =
      ktSingularChainToCoeff R X 0 (ktSingularBoundaryOne X (FreeAbelianGroup.of smp))
    rw [ktSingularChainToCoeff_of,ktSingularCoeffDOne_generator,ktSingularBoundaryOne,
      FreeAbelianGroup.lift_apply_of,map_sub,ktSingularChainToCoeff_of,ktSingularChainToCoeff_of]
  exact DFunLike.congr_fun h c

theorem ktSingularCoeffDTwo_commutes_with_integral (c : KTSingularChain X 2) :
    ktSingularCoeffDTwo R X (ktSingularChainToCoeff R X 2 c) =
      ktSingularChainToCoeff R X 1 (ktSingularBoundaryTwo X c) := by
  have h : (ktSingularCoeffDTwo R X).toAddMonoidHom.comp (ktSingularChainToCoeff R X 2) =
      (ktSingularChainToCoeff R X 1).comp (ktSingularBoundaryTwo X) := by
    apply FreeAbelianGroup.lift_ext
    intro smp
    change ktSingularCoeffDTwo R X (ktSingularChainToCoeff R X 2 (FreeAbelianGroup.of smp)) =
      ktSingularChainToCoeff R X 1 (ktSingularBoundaryTwo X (FreeAbelianGroup.of smp))
    rw [ktSingularChainToCoeff_of,ktSingularCoeffDTwo_generator,ktSingularBoundaryTwo_generator,map_add,map_sub]
    simp only [ktSingularChainToCoeff_of]
  exact DFunLike.congr_fun h c

theorem ktSingularCoeffSingle_eq_smul_gen {n : ℕ} (smp : KTSingularSimplex X n) (a : R) :
    Finsupp.single smp a = a • ktSingularCoeffGen R X smp := by
  rw [ktSingularCoeffGen,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem ktSingularCoeffDOne_comp_DTwo :
    (ktSingularCoeffDOne R X).comp (ktSingularCoeffDTwo R X) = 0 := by
  apply Finsupp.lhom_ext
  intro smp a
  rw [show Finsupp.single smp a = a • ktSingularCoeffGen R X smp from
    ktSingularCoeffSingle_eq_smul_gen R X smp a, map_smul,LinearMap.zero_apply]
  suffices h :
      (ktSingularCoeffDOne R X).comp (ktSingularCoeffDTwo R X) (ktSingularCoeffGen R X smp) = 0 by
    rw [h,smul_zero]
  change ktSingularCoeffDOne R X (ktSingularCoeffDTwo R X (ktSingularCoeffGen R X smp)) = 0
  rw [← ktSingularChainToCoeff_of,ktSingularCoeffDTwo_commutes_with_integral,
    ktSingularCoeffDOne_commutes_with_integral]
  have hzero := DFunLike.congr_fun (ktSingularBoundaryOne_comp_two X) (FreeAbelianGroup.of smp)
  change ktSingularBoundaryOne X (ktSingularBoundaryTwo X (FreeAbelianGroup.of smp)) = 0 at hzero
  rw [hzero,map_zero]

set_option backward.isDefEq.respectTransparency true

abbrev KTSingularCoeffCycles := (ktSingularCoeffDOne R X).ker

def ktSingularCoeffBoundaryIntoCycles :
    KTSingularCoeffChain R X 2 →ₗ[R] KTSingularCoeffCycles R X :=
  (ktSingularCoeffDTwo R X).codRestrict (ktSingularCoeffDOne R X).ker
    fun c => DFunLike.congr_fun (ktSingularCoeffDOne_comp_DTwo R X) c

abbrev KTLiteralCoeffHOne : Type _ :=
  KTCoeffModuleQuotient R (↥(KTSingularCoeffCycles R X)) (ktSingularCoeffBoundaryIntoCycles R X).range

abbrev ktSingularCoeffCycleClass : KTSingularCoeffCycles R X →ₗ[R] KTLiteralCoeffHOne R X :=
  @ktCoeffModuleQuotientMk R (↥(KTSingularCoeffCycles R X)) ‹CommRing R›
    (KTSingularCoeffCycles R X).addCommGroup (KTSingularCoeffCycles R X).module
    (ktSingularCoeffBoundaryIntoCycles R X).range

abbrev ktSingularCoeffCycleClass_killsBoundary (c : KTSingularCoeffChain R X 2) :=
  @ktCoeffModuleQuotientMk_of_range R (↥(KTSingularCoeffCycles R X)) ‹CommRing R›
    (KTSingularCoeffCycles R X).addCommGroup (KTSingularCoeffCycles R X).module
    (KTSingularCoeffChain R X 2) inferInstance inferInstance
    (ktSingularCoeffBoundaryIntoCycles R X) c

def ktSingularCycleToCoeff :
    KTSingularCyclesOne X →+ KTSingularCoeffCycles R X :=
  ((ktSingularChainToCoeff R X 1).comp (ktSingularBoundaryOne X).ker.subtype).codRestrict
    (ktSingularCoeffDOne R X).ker (by
      intro c
      change ktSingularCoeffDOne R X (ktSingularChainToCoeff R X 1 c.1) = 0
      rw [ktSingularCoeffDOne_commutes_with_integral,show ktSingularBoundaryOne X c.1 = 0 from c.2,map_zero])

theorem ktSingularCycleToCoeff_boundary (c : KTSingularChain X 2) :
    ktSingularCycleToCoeff R X (ktSingularBoundaryIntoCycles X c) =
      ktSingularCoeffBoundaryIntoCycles R X (ktSingularChainToCoeff R X 2 c) := by
  apply Subtype.ext
  exact (ktSingularCoeffDTwo_commutes_with_integral R X c).symm

def ktSingularHOneToCoeff : KTLiteralSingularHOne X →+ KTLiteralCoeffHOne R X :=
  QuotientAddGroup.lift (ktSingularBoundaryIntoCycles X).range ((ktSingularCoeffCycleClass R X).toAddMonoidHom.comp
    (ktSingularCycleToCoeff R X)) (by
      rintro _ ⟨c,rfl⟩
      change ktSingularCoeffCycleClass R X (ktSingularCycleToCoeff R X (ktSingularBoundaryIntoCycles X c)) = 0
      rw [ktSingularCycleToCoeff_boundary]
      exact ktSingularCoeffCycleClass_killsBoundary R X (ktSingularChainToCoeff R X 2 c))

theorem ktSingularHOneToCoeff_class (c : KTSingularCyclesOne X) :
    ktSingularHOneToCoeff R X (ktSingularHOneClass X c) =
      ktSingularCoeffCycleClass R X (ktSingularCycleToCoeff R X c) := rfl

#print axioms ktSingularCoeffDOne_commutes_with_integral
#print axioms ktSingularCoeffDTwo_commutes_with_integral
#print axioms ktSingularCoeffDOne_comp_DTwo
#print axioms ktSingularCycleToCoeff_boundary
#print axioms ktSingularHOneToCoeff_class

end CannasHarness.Ch17ActualKodairaThurston
