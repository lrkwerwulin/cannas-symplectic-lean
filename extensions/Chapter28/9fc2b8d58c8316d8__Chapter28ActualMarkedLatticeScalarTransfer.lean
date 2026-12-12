import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
namespace CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Smooth.Ch27ClosedLiftLattice

variable {I N:Type} [Fintype I]

/-- Only the actual integer coordinate map is extended. Its real
linear map is fixed by the standard coordinate columns. -/
def actualIntegralCoordinateRealExtension (L:(I→ℤ)→ₗ[ℤ](N→ℤ)) : (I→ℝ)→ₗ[ℝ](N→ℝ) :=
  (Pi.basisFun ℝ I).constr ℝ (fun i↦realIntegerLatticePoint (L (Pi.basisFun ℤ I i)))

theorem actualIntegralCoordinateRealExtension_eval (L:(I→ℤ)→ₗ[ℤ](N→ℤ))
    (x:I→ℝ) (n:N) :
    actualIntegralCoordinateRealExtension L x n=∑ i:I,x i*(L (Pi.basisFun ℤ I i) n:ℝ) := by
  have hSum : (∑ i:I,x i • Pi.basisFun ℝ I i)=x := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ I).sum_repr x
  calc
    actualIntegralCoordinateRealExtension L x n=
        actualIntegralCoordinateRealExtension L (∑ i:I,x i • Pi.basisFun ℝ I i) n := by rw [hSum]
    _=∑ i:I,x i*(L (Pi.basisFun ℤ I i) n:ℝ) := by
      rw [map_sum,Finset.sum_apply]
      simp only [map_smul,actualIntegralCoordinateRealExtension,Basis.constr_basis,Pi.smul_apply]
      rfl

theorem actualIntegralCoordinateRealExtension_cast (L:(I→ℤ)→ₗ[ℤ](N→ℤ)) (z:I→ℤ) :
    actualIntegralCoordinateRealExtension L (realIntegerLatticePoint z)=realIntegerLatticePoint (L z) := by
  have hSum : (∑ i:I,z i • Pi.basisFun ℤ I i)=z := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℤ I).sum_repr z
  funext n
  have hZ : L z n=∑ i:I,z i*L (Pi.basisFun ℤ I i) n := by
    calc
      L z n=L (∑ i:I,z i • Pi.basisFun ℤ I i) n := by rw [hSum]
      _=∑ i:I,z i*L (Pi.basisFun ℤ I i) n := by
        rw [map_sum,Finset.sum_apply]
        simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  rw [actualIntegralCoordinateRealExtension_eval]
  change (∑ i:I,(z i:ℝ)*(L (Pi.basisFun ℤ I i) n:ℝ))=(L z n:ℝ)
  rw [hZ]
  push_cast
  rfl

theorem actualIntegralUnitBasis_realification (i:I) :
    realIntegerLatticePoint (Pi.basisFun ℤ I i)=Pi.basisFun ℝ I i := by
  classical
  funext k
  simp only [realIntegerLatticePoint,Pi.basisFun_apply,Pi.single_apply]
  split <;> norm_num

variable [Fintype N]

/-- The two actual integer maps give real inverses on their exact
coordinate columns. This is used to read the full line space
without assuming a basis theorem for the original H. -/
def actualIntegralCoordinateRealEquiv (L:(I→ℤ)≃ₗ[ℤ](N→ℤ)) : (I→ℝ)≃ₗ[ℝ](N→ℝ) := by
  let f := actualIntegralCoordinateRealExtension L.toLinearMap
  let g := actualIntegralCoordinateRealExtension L.symm.toLinearMap
  have hFG : f.comp g=LinearMap.id := by
    apply (Pi.basisFun ℝ N).ext
    intro i
    change f (g (Pi.basisFun ℝ N i))=Pi.basisFun ℝ N i
    rw [←actualIntegralUnitBasis_realification]
    change actualIntegralCoordinateRealExtension L.toLinearMap
      (actualIntegralCoordinateRealExtension L.symm.toLinearMap (realIntegerLatticePoint (Pi.basisFun ℤ N i)))=_
    rw [actualIntegralCoordinateRealExtension_cast,actualIntegralCoordinateRealExtension_cast]
    exact congrArg realIntegerLatticePoint (L.apply_symm_apply (Pi.basisFun ℤ N i))
  have hGF : g.comp f=LinearMap.id := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    change g (f (Pi.basisFun ℝ I i))=Pi.basisFun ℝ I i
    rw [←actualIntegralUnitBasis_realification]
    change actualIntegralCoordinateRealExtension L.symm.toLinearMap
      (actualIntegralCoordinateRealExtension L.toLinearMap (realIntegerLatticePoint (Pi.basisFun ℤ I i)))=_
    rw [actualIntegralCoordinateRealExtension_cast,actualIntegralCoordinateRealExtension_cast]
    exact congrArg realIntegerLatticePoint (L.symm_apply_apply (Pi.basisFun ℤ I i))
  exact LinearEquiv.ofLinear f g hFG hGF

theorem actualIntegralCoordinateRealEquiv_apply (L:(I→ℤ)≃ₗ[ℤ](N→ℤ)) (x:I→ℝ) :
    actualIntegralCoordinateRealEquiv L x=actualIntegralCoordinateRealExtension L.toLinearMap x := rfl

theorem actualIntegralCoordinateRealEquiv_symm_apply (L:(I→ℤ)≃ₗ[ℤ](N→ℤ)) (x:N→ℝ) :
    (actualIntegralCoordinateRealEquiv L).symm x=actualIntegralCoordinateRealExtension L.symm.toLinearMap x := rfl

omit [Fintype N] in
/-- The literal period-one map and the actual real extension commute
with the same integer monomial rows. Signs and 2π are kept exactly. -/
theorem actualIntegralCoordinateRealExtension_period (L:(I→ℤ)→ₗ[ℤ](N→ℤ))
    (x:I→ℝ) (n:N) :
    actualTorusPeriodization (actualIntegralCoordinateRealExtension L x) n=
      ∏ i:I,(actualTorusPeriodization x i)^(L (Pi.basisFun ℤ I i) n) := by
  classical
  let a (i:I) := L (Pi.basisFun ℤ I i) n
  have he (b:I→ℝ) (s:Finset I) :
      Circle.exp (∑ i∈s,b i)=∏ i∈s,Circle.exp (b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,Circle.exp_add,ih]
  change Circle.exp (2*Real.pi*(actualIntegralCoordinateRealExtension L x n))=
    ∏ i:I,(Circle.exp (2*Real.pi*x i))^(a i)
  rw [actualIntegralCoordinateRealExtension_eval,Finset.mul_sum,he]
  refine Finset.prod_congr rfl (fun i _↦?_ )
  rw [←Circle.exp_intCast_mul]
  congr 1
  change 2*Real.pi*(x i*(a i:ℝ))=(a i:ℝ)*(2*Real.pi*x i)
  ring

#print axioms actualIntegralCoordinateRealExtension_cast
#print axioms actualIntegralCoordinateRealEquiv
#print axioms actualIntegralCoordinateRealExtension_period
end CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
