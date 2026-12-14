import CannasHarness.Chapter17ActualKodairaThurstonLiteralCoefficientChains
import CannasHarness.Chapter17ActualKodairaThurstonSingularHOneComparison
import Mathlib.Tactic.FinCases

/-! The integral winding extends to the actual coefficient-linear chain
modules. The coefficient-linear reconstruction on three standard
vectors is compatible with the integer inverse. No flatness supplies
either of these statements. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function
open scoped BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktSingularIntCoord (t : Triple) (i : Fin 3) : ℤ :=
  match i.val with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2

def ktSingularIntBasis (i : Fin 3) : Triple :=
  match i.val with | 0 => (1,0,0) | 1 => (0,1,0) | _ => (0,0,1)

def ktSingularCastTriple (R : Type*) [CommRing R] : Triple →+ (Fin 3 → R) where
  toFun t i := (ktSingularIntCoord t i : R)
  map_zero' := by
    funext i
    fin_cases i <;> simp [ktSingularIntCoord]
  map_add' := by
    intro s t
    funext i
    fin_cases i <;> simp [ktSingularIntCoord]

theorem ktSingularIntBasis_expansion (t : Triple) :
    (∑ i : Fin 3, ktSingularIntCoord t i • ktSingularIntBasis i) = t := by
  rcases t with ⟨a,b,c⟩
  rw [Fin.sum_univ_three]
  change a • ((1:ℤ),0,0) + b • ((0:ℤ),1,0) + c • ((0:ℤ),0,1) = (a,b,c)
  apply Prod.ext
  · simp
  · apply Prod.ext <;> simp

theorem ktSingularCastTriple_basis (R : Type*) [CommRing R] (i : Fin 3) :
    ktSingularCastTriple R (ktSingularIntBasis i) = (Pi.single i (1:R) : Fin 3 → R) := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [ktSingularCastTriple,ktSingularIntBasis,
    ktSingularIntCoord,Pi.single_apply]

variable (R : Type*) [CommRing R]

def ktSingularCoeffWindingOnChain (s : KTSingularRepresentatives) :
    KTSingularCoeffChain R ActualKTQuotient 1 →ₗ[R] (Fin 3 → R) :=
  Finsupp.linearCombination R (fun e => ktSingularCastTriple R (ktSingularWindingOnEdge s e))

theorem ktSingularCoeffWindingOnChain_natural (s : KTSingularRepresentatives)
    (c : KTSingularChain ActualKTQuotient 1) :
    ktSingularCoeffWindingOnChain R s (ktSingularChainToCoeff R ActualKTQuotient 1 c) =
      ktSingularCastTriple R (ktSingularWindingOnChain s c) := by
  have h : (ktSingularCoeffWindingOnChain R s).toAddMonoidHom.comp
      (ktSingularChainToCoeff R ActualKTQuotient 1) =
        (ktSingularCastTriple R).comp (ktSingularWindingOnChain s) := by
    apply FreeAbelianGroup.lift_ext
    intro e
    change ktSingularCoeffWindingOnChain R s
      (ktSingularChainToCoeff R ActualKTQuotient 1 (FreeAbelianGroup.of e)) =
        ktSingularCastTriple R (ktSingularWindingOnChain s (FreeAbelianGroup.of e))
    rw [ktSingularChainToCoeff_of]
    simp only [ktSingularCoeffWindingOnChain,ktSingularCoeffGen,Finsupp.linearCombination_single,one_smul,
      ktSingularWindingOnChain,FreeAbelianGroup.lift_apply_of]
  exact DFunLike.congr_fun h c

theorem ktSingularCoeffWinding_kills_boundary (s : KTSingularRepresentatives) :
    (ktSingularCoeffWindingOnChain R s).comp (ktSingularCoeffDTwo R ActualKTQuotient) = 0 := by
  apply Finsupp.lhom_ext
  intro e a
  change ((ktSingularCoeffWindingOnChain R s).comp (ktSingularCoeffDTwo R ActualKTQuotient))
     (Finsupp.single e a) = 0
  rw [ktSingularCoeffSingle_eq_smul_gen R ActualKTQuotient e a,map_smul]
  suffices he : ((ktSingularCoeffWindingOnChain R s).comp (ktSingularCoeffDTwo R ActualKTQuotient))
      (ktSingularCoeffGen R ActualKTQuotient e) = 0 by rw [he,smul_zero]
  change ktSingularCoeffWindingOnChain R s
      (ktSingularCoeffDTwo R ActualKTQuotient (ktSingularCoeffGen R ActualKTQuotient e)) = 0
  rw [← ktSingularChainToCoeff_of,ktSingularCoeffDTwo_commutes_with_integral,
    ktSingularCoeffWindingOnChain_natural]
  have h := DFunLike.congr_fun (ktSingularWinding_kills_actual_boundary s) (FreeAbelianGroup.of e)
  change ktSingularWindingOnChain s (ktSingularBoundaryTwo ActualKTQuotient (FreeAbelianGroup.of e)) = 0 at h
  rw [h,map_zero]

def ktSingularHOneCoeffWinding (s : KTSingularRepresentatives) :
    KTLiteralCoeffHOne R ActualKTQuotient →ₗ[R] (Fin 3 → R) :=
  @ktCoeffModuleQuotientLift R (↥(KTSingularCoeffCycles R ActualKTQuotient)) ‹CommRing R›
    (KTSingularCoeffCycles R ActualKTQuotient).addCommGroup (KTSingularCoeffCycles R ActualKTQuotient).module
    (ktSingularCoeffBoundaryIntoCycles R ActualKTQuotient).range (Fin 3 → R) inferInstance inferInstance
    ((ktSingularCoeffWindingOnChain R s).comp (ktSingularCoeffDOne R ActualKTQuotient).ker.subtype) (by
      rintro _ ⟨c,rfl⟩
      change ktSingularCoeffWindingOnChain R s (ktSingularCoeffDTwo R ActualKTQuotient c) = 0
      exact DFunLike.congr_fun (ktSingularCoeffWinding_kills_boundary R s) c)

theorem ktSingularHOneCoeffWinding_class (s : KTSingularRepresentatives)
    (c : KTSingularCoeffCycles R ActualKTQuotient) :
    ktSingularHOneCoeffWinding R s (ktSingularCoeffCycleClass R ActualKTQuotient c) =
      ktSingularCoeffWindingOnChain R s c.1 := rfl

theorem ktSingularHOneCoeffWinding_natural (s : KTSingularRepresentatives)
    (a : KTLiteralSingularHOne ActualKTQuotient) :
    ktSingularHOneCoeffWinding R s (ktSingularHOneToCoeff R ActualKTQuotient a) =
        ktSingularCastTriple R (ktSingularHOneWinding s a) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
    (ktSingularBoundaryIntoCycles ActualKTQuotient).range a
  change ktSingularHOneCoeffWinding R s (ktSingularHOneToCoeff R ActualKTQuotient
    (ktSingularHOneClass ActualKTQuotient c)) =
      ktSingularCastTriple R (ktSingularHOneWinding s (ktSingularHOneClass ActualKTQuotient c))
  rw [ktSingularHOneToCoeff_class,ktSingularHOneCoeffWinding_class,ktSingularHOneWinding_cycleClass]
  exact ktSingularCoeffWindingOnChain_natural R s c.1

def ktSingularFromCoeffWinding (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    (Fin 3 → R) →ₗ[R] KTLiteralCoeffHOne R ActualKTQuotient :=
  Fintype.linearCombination R fun i =>
    ktSingularHOneToCoeff R ActualKTQuotient (ktSingularFromIntegralWinding s q (ktSingularIntBasis i))

theorem ktSingularFromCoeffWinding_basis (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) :
    ktSingularFromCoeffWinding R s q (Pi.single i 1) =
      ktSingularHOneToCoeff R ActualKTQuotient (ktSingularFromIntegralWinding s q (ktSingularIntBasis i)) := by
  rw [ktSingularFromCoeffWinding,Fintype.linearCombination_apply_single,one_smul]

theorem ktSingularFromCoeffWinding_natural (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (t : Triple) :
    ktSingularFromCoeffWinding R s q (ktSingularCastTriple R t) =
      ktSingularHOneToCoeff R ActualKTQuotient (ktSingularFromIntegralWinding s q t) := by
  unfold ktSingularFromCoeffWinding
  rw [Fintype.linearCombination_apply]
  conv_rhs => rw [← ktSingularIntBasis_expansion t]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,← Int.cast_smul_eq_zsmul R]
  rfl

theorem ktSingularHOneCoeffWinding_left_inverse (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    LeftInverse (ktSingularHOneCoeffWinding R s) (ktSingularFromCoeffWinding R s q) := by
  intro t
  have hb (i : Fin 3) :
      ktSingularHOneCoeffWinding R s (ktSingularHOneToCoeff R ActualKTQuotient
        (ktSingularFromIntegralWinding s q (ktSingularIntBasis i))) = Pi.single i 1 := by
    rw [ktSingularHOneCoeffWinding_natural,
      ktSingularHOneWinding_left_inverse s q (ktSingularIntBasis i),ktSingularCastTriple_basis]
  rw [ktSingularFromCoeffWinding,Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,hb]
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

#print axioms ktSingularCastTriple_basis
#print axioms ktSingularCoeffWindingOnChain_natural
#print axioms ktSingularCoeffWinding_kills_boundary
#print axioms ktSingularHOneCoeffWinding_natural
#print axioms ktSingularFromCoeffWinding_natural
#print axioms ktSingularHOneCoeffWinding_left_inverse

end CannasHarness.Ch17ActualKodairaThurston
