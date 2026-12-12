import CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module BigOperators
namespace CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer

variable {I K : Type}

theorem actualPeriodOneCircle_eq_one_iff (r : ℝ) :
    periodOneCircle r=1 ↔ ∃ z : ℤ,(z:ℝ)=r := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Circle.exp_eq_one.mp h
    rw [mul_comm (z:ℝ)] at hz
    exact ⟨z,(mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hz).symm⟩
  · rintro ⟨z,rfl⟩
    exact Circle.exp_two_pi_mul_int z

theorem actualPeriod_one_iff_integral (x : I→ℝ) :
    actualTorusPeriodization x=1 ↔ ∃ z : I→ℤ,realIntegerLatticePoint z=x := by
  constructor
  · intro h
    have h' (i:I) : ∃ z : ℤ,(z:ℝ)=x i :=
      (actualPeriodOneCircle_eq_one_iff (x i)).mp (congrFun h i)
    choose z hz using h'
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    exact actualTorusPeriodization_integer z

theorem actualWeightIntegerCast_injective :
    Injective (realIntegerLatticePoint (I:=I)) :=
  fun _ _ h↦funext (fun i↦Int.cast_injective (congrFun h i))

theorem actualWeightPeriod_surjective :
    Surjective (actualTorusPeriodization (I:=I)) := by
  intro c
  have h (i:I) : ∃ t : ℝ,periodOneCircle t=c i := periodOneCircle_surjective_open.1 (c i)
  choose t ht using h
  exact ⟨t,funext ht⟩

variable [Fintype I]

/-- The exact integer exponents evaluated on the actual normalized circle product. -/
def actualWeightPhaseHom (A : Matrix K I ℤ) : (I→Circle)→*(K→Circle) where
  toFun c k := ∏ i:I,(c i)^(A k i)
  map_one' := by funext k; simp
  map_mul' a b := by funext k; simp [mul_zpow,Finset.prod_mul_distrib]

theorem actualWeightPhaseHom_continuous (A : Matrix K I ℤ) :
    Continuous (actualWeightPhaseHom A) := by
  apply continuous_pi
  intro k
  change Continuous (fun (c:I→Circle)↦∏ i:I,(c i)^(A k i))
  exact continuous_finsetProd _ (fun i _↦(continuous_apply i).zpow (A k i))

theorem actualWeightMatrix_basis_eval (A : Matrix K I ℤ) (i:I) (k:K) :
    A.mulVecLin (Pi.basisFun ℤ I i) k=A k i := by
  classical
  simp [Pi.basisFun_apply]

/-- Same forward and inverse realification machinery for any exact integer matrix.
No choice of a real inverse changes the integer exponent interpretation. -/
theorem actualWeightPhaseHom_period (A : Matrix K I ℤ) (x : I→ℝ) :
    actualWeightPhaseHom A (actualTorusPeriodization x)=
      actualTorusPeriodization (actualIntegralCoordinateRealExtension A.mulVecLin x) := by
  funext k
  change (∏ i:I,(actualTorusPeriodization x i)^(A k i))=_
  rw [actualIntegralCoordinateRealExtension_period]
  exact Finset.prod_congr rfl (fun i _↦by rw [actualWeightMatrix_basis_eval])

/-- Faithfulness on the whole marked torus forces the real derivative
to be injective: a nonzero real kernel vector has a half-period multiple. -/
theorem actualWeightReal_injective (A : Matrix K I ℤ)
    (hA : Injective (actualWeightPhaseHom A)) :
    Injective (actualIntegralCoordinateRealExtension A.mulVecLin) := by
  let L := actualIntegralCoordinateRealExtension A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change L x=0 at hx
  funext i
  change x i=0
  by_contra h
  let a : ℝ := (1/2)/x i
  have hai : (a • x) i=1/2 := by
    change (1/2)/x i*x i=1/2
    exact div_mul_cancel₀ _ h
  have hz : L (a • x)=0 := by rw [map_smul,hx,smul_zero]
  have hP := actualWeightPhaseHom_period A (a • x)
  change actualWeightPhaseHom A (actualTorusPeriodization (a • x))=actualTorusPeriodization (L (a • x)) at hP
  rw [hz,actualTorusPeriodization_zero,←map_one (actualWeightPhaseHom A)] at hP
  have he : Circle.exp (2*Real.pi*((a • x) i))=1 := congrFun (hA hP) i
  rw [hai,show (2:ℝ)*Real.pi*(1/2)=Real.pi by ring] at he
  exact Circle.exp_pi_ne_one he

variable [Fintype K]

/-- In equal rank the real preimage of each integer point is integral,
detected by the literal period-one covering and full phase faithfulness. -/
theorem actualWeightMatrix_integer_bijective (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A)) :
    Bijective A.mulVecLin := by
  let L := actualIntegralCoordinateRealExtension A.mulVecLin
  have hi : Injective L := actualWeightReal_injective A hA
  have hDim : finrank ℝ (I→ℝ)=finrank ℝ (K→ℝ) := by simpa using hRank
  have hs : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hi
  constructor
  · intro a b hab
    apply actualWeightIntegerCast_injective
    apply hi
    change actualIntegralCoordinateRealExtension A.mulVecLin (realIntegerLatticePoint a)=
      actualIntegralCoordinateRealExtension A.mulVecLin (realIntegerLatticePoint b)
    rw [actualIntegralCoordinateRealExtension_cast,actualIntegralCoordinateRealExtension_cast,hab]
  · intro b
    obtain ⟨x,hx⟩ := hs (realIntegerLatticePoint b)
    have hp := actualWeightPhaseHom_period A x
    change actualWeightPhaseHom A (actualTorusPeriodization x)=actualTorusPeriodization (L x) at hp
    rw [hx,actualTorusPeriodization_integer,←map_one (actualWeightPhaseHom A)] at hp
    obtain ⟨z,hz⟩ := (actualPeriod_one_iff_integral x).mp (hA hp)
    refine ⟨z,actualWeightIntegerCast_injective ?_⟩
    rw [←actualIntegralCoordinateRealExtension_cast,hz]
    exact hx

def actualWeightLatticeEquiv (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A)) :
    (I→ℤ)≃ₗ[ℤ](K→ℤ) :=
  LinearEquiv.ofBijective A.mulVecLin (actualWeightMatrix_integer_bijective A hRank hA)

theorem actualWeightLatticeEquiv_apply (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A))
    (u : I→ℤ) : actualWeightLatticeEquiv A hRank hA u=A.mulVecLin u := rfl

/-- Both sides of the actual period comparison use the same integer equivalence. -/
theorem actualWeightLattice_real_period_both (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A)) :
    let L := actualWeightLatticeEquiv A hRank hA
    let R := actualIntegralCoordinateRealEquiv L
    (∀ x:I→ℝ,actualWeightPhaseHom A (actualTorusPeriodization x)=actualTorusPeriodization (R x)) ∧
    (∀ y:K→ℝ,actualWeightPhaseHom A (actualTorusPeriodization (R.symm y))=actualTorusPeriodization y) := by
  let L := actualWeightLatticeEquiv A hRank hA
  let R := actualIntegralCoordinateRealEquiv L
  have h (x:I→ℝ) : actualWeightPhaseHom A (actualTorusPeriodization x)=actualTorusPeriodization (R x) :=
    actualWeightPhaseHom_period A x
  refine ⟨h,fun y↦?_⟩
  rw [h,R.apply_symm_apply]

theorem actualWeightPhaseHom_bijective (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A)) :
    Bijective (actualWeightPhaseHom A) := by
  refine ⟨hA,?_⟩
  intro c
  obtain ⟨y,rfl⟩ := actualWeightPeriod_surjective c
  exact ⟨_,(actualWeightLattice_real_period_both A hRank hA).2 y⟩

#print axioms actualPeriod_one_iff_integral
#print axioms actualWeightReal_injective
#print axioms actualWeightMatrix_integer_bijective
#print axioms actualWeightLattice_real_period_both
#print axioms actualWeightPhaseHom_bijective
end CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
