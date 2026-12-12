import CannasHarness.Chapter29KernelHamiltonianTensor
import CannasHarness.Chapter28ActualNormalTorusExactness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Original real-normal kernel directions are realized by actual
one-parameter subgroups in the UNCHANGED native monomial kernel.
No LieGroup structure on the subgroup or abstract Lie identification
is silently installed. Angular velocities are literal radians. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
namespace CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D)
  (h0 : ∀i,(Z0 i).val=R0 i) (s : Finset I)

include h0 in
/-- The ACTUAL real normal map and the integer monomial map have the
same derivative coordinates, proved from the original period frame. -/
theorem actual_real_normal_coordinate_formula (x : s→ℝ) (j : Fin m) :
    literalRealNormalMap (actualSelectedNormalCoordinates Gamma normal Z0 s) x j=
      R0.coord j (actualOriginalRealNormalMap Gamma normal s x) := by
  classical
  have hCoeff (i : s) : R0.coord j (normal i.val).val=(Z0.repr (normal i.val) j : ℝ) := by
    have h := congrArg (fun a : Gamma ↦ Gamma.subtype a) (Z0.sum_repr (normal i.val))
    have hn : (∑k,(Z0.repr (normal i.val) k : ℝ)•R0 k)=(normal i.val).val := by
      simpa only [map_sum,map_zsmul,AddSubgroup.subtype_apply,← Int.cast_smul_eq_zsmul ℝ,h0] using h
    rw [← hn,map_sum]
    simp [Basis.coord_apply,Finsupp.single_apply]
  change (∑i,(Z0.repr (normal i.val) j : ℝ)*x i)=
    R0.coord j (∑i,x i•(normal i.val).val)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,hCoeff]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

include h0 in
theorem actual_real_normal_kernel_matrix_zero
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    literalRealNormalMap (actualSelectedNormalCoordinates Gamma normal Z0 s) v.val=0 := by
  funext j
  rw [actual_real_normal_coordinate_formula Gamma normal Z0 R0 h0 s]
  have hv : actualOriginalRealNormalMap Gamma normal s v.val=0 := v.property
  rw [hv,map_zero]
  rfl

/-- Actual exponential into the native original kernel, no supplied
subgroup/curve witness. Only original full period normalization. -/
def actualOriginalKernelExp (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)).ker :=
  ⟨nativeProductExp v.val,by
    change literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s) (nativeProductExp v.val)=1
    rw [literalIntegerTorusMap_exp,actual_real_normal_kernel_matrix_zero Gamma normal Z0 R0 h0 s v,nativeProductExp_zero]⟩

def actualOriginalKernelOneParameter
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t : ℝ) :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)).ker :=
  actualOriginalKernelExp Gamma normal Z0 R0 h0 s (t•v)

theorem actualOriginalKernelOneParameter_value
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t : ℝ) (i : s) :
    (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).val i=Circle.exp (t*v.val i) := rfl

theorem actualOriginalKernelOneParameter_zero
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v 0=1 := by
  apply Subtype.ext
  funext i
  rw [actualOriginalKernelOneParameter_value]
  simp

theorem actualOriginalKernelOneParameter_add
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t r : ℝ) :
    actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v (t+r)=
      actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t*
        actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v r := by
  apply Subtype.ext
  funext i
  change Circle.exp ((t+r)*v.val i)=Circle.exp (t*v.val i)*Circle.exp (r*v.val i)
  rw [add_mul,Circle.exp_add]

theorem actualOriginalKernelOneParameter_continuous
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    Continuous (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ ↦ nativeProductExp (t•v.val))
  exact nativeProductExp_continuous.comp (continuous_id.smul continuous_const)

/-- Literal diagonal action by that ORIGINAL subgroup, not a chosen
linear field declared to be an orbit derivative. -/
def actualKernelOrbitCurve (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (z : s→ℂ) (t : ℝ) : s→ℂ :=
  (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).val•z

theorem actualKernelOrbitCurve_value (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (z : s→ℂ) (t : ℝ) (i : s) :
    actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t i=
      Complex.exp ((t*v.val i : ℝ)*Complex.I)*z i := by
  change ((Circle.exp (t*v.val i) : Circle) : ℂ)*z i=_
  rw [Circle.coe_exp]

/-- The actual original subgroup orbit curve is ambient C-infinity
for ALL real times; no smooth subgroup structure is assumed. -/
theorem actualKernelOrbitCurve_contDiff
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) :
    ContDiff ℝ ∞ (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z) := by
  apply contDiff_pi.mpr
  intro i
  simp_rw [actualKernelOrbitCurve_value]
  have hr : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t*v.val i : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
  exact ((hr.mul (contDiff_const (c := Complex.I))).cexp).mul contDiff_const

/-- True native derivative of the ORIGINAL kernel orbit at identity. -/
theorem actualKernelOrbitCurve_hasDerivAt_zero
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) :
    HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z)
      (actualKernelFundamental Gamma normal s z v) 0 := by
  apply hasFDerivAtFilter_pi'.mpr
  intro i
  change HasDerivAt (fun t : ℝ ↦ actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t i)
    (actualKernelFundamental Gamma normal s z v i) 0
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (v.val i)).ofReal_comp.mul_const Complex.I).cexp).mul_const (z i)
  convert! h using 1
  rw [actualKernelFundamental_value]
  simp

/-- Same literal moment value at EVERY real orbit time and EVERY
ambient point, before restricting to the zero level. -/
theorem actualKernelOrbitCurve_moment_invariant (bounds : I→ℝ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) (t : ℝ) :
    actualRestrictedKernelMoment Gamma normal bounds s
      (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t)=
        actualRestrictedKernelMoment Gamma normal bounds s z := by
  ext a
  change (∑i,a.val i*(bounds i.val-Complex.normSq
    (((actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).val i : ℂ)*z i)/2))=_
  simp only [Complex.normSq_mul,Circle.normSq_coe,one_mul]
  rfl

end CannasHarness.Chapter29ActualNormalKernelOneParameter
