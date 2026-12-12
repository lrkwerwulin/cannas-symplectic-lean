import CannasHarness.Chapter28ActualStockMomentGlobalSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActualNativeIntegralSupportBridge
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {N I J:Type} [Fintype N] [Fintype I] [Fintype J]

/-- A period-one jet of a literal lattice vector has the actual
integer coefficients in the original native tangent basis, even for
an independently chosen complete mark. The map is the true stock
exponential jet, not a substitute linear coordinate copy. -/
theorem actualStockPeriodJet_repr_integral_coordinates
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (z:N→ℤ) (i:I⊕J) :
    (actualBookMarkedNativeBasis R).repr
      (actualStockPeriodExponentialJet (realIntegerLatticePoint z)) i=(B.repr z i:ℝ) := by
  classical
  let c : I⊕J→ℤ := B.repr z
  have hc : z=∑ k:I⊕J,c k•B k := (B.sum_repr z).symm
  have hC : realIntegerLatticePoint z=∑ k:I⊕J,(c k:ℝ)•R k := by
    calc
      realIntegerLatticePoint z=realIntegerLatticePoint (∑ k:I⊕J,c k•B k) := congrArg _ hc
      _=∑ k:I⊕J,(c k:ℝ)•R k := by
        funext n
        simp only [←hR,realIntegerLatticePoint,Finset.sum_apply,Pi.smul_apply,
          Int.cast_sum,zsmul_eq_mul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        change (((c k * B k n : ℤ):ℝ)) = _
        exact Int.cast_mul _ _
  let b := actualBookMarkedNativeBasis R
  have hp : actualStockPeriodExponentialJet (realIntegerLatticePoint z)=∑ k:I⊕J,(c k:ℝ)•b k := by
    rw [hC,map_sum]
    simp only [b,actualBookMarkedNativeBasis_apply,map_smul]
  rw [hp]
  change b.repr (∑ k:I⊕J,(c k:ℝ)•b k) i=_
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,b.repr_self_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,c]

#print axioms actualStockPeriodJet_repr_integral_coordinates
end CannasHarness.Chapter28ActualNativeIntegralSupportBridge
