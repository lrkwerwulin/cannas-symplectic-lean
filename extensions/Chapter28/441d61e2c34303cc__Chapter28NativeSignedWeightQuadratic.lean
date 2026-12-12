import CannasHarness.Chapter28NativeRayleighAngularJets
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! Exact SIGNED quadratic tensor formula in true ON character coordinates.
Angular rates are actual native Rayleigh derivatives, not presumed integer
weights. This is calibrated to i_X omega=dH and Im(inner)=omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace
namespace CannasHarness.Chapter28NativeSignedWeightQuadratic
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeRayleighAngularJets

/-- The sign cannot be guessed: with conjugate-linear-FIRST inner and
Im(inner)=B, an actual i*angular-rate operator has NEGATIVE quadratic. -/
theorem angularScalar_signed_imaginary (theta : ℝ) (z : ℂ) :
    ((starRingEnd ℂ) (Complex.I*(theta : ℂ)*z)*z).im= -theta*‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

variable {H V P : Type*} [Group H] [TopologicalSpace H] [IsMulCommutative H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (rho : H→*(V≃ₗᵢ[ℂ]V)) (hc : ∀v : V,Continuous (fun h : H ↦ rho h v))
local notation "e" => nativeTrueCharacterOrthonormalBasis rho hc
variable (R : P→(V→L[ℝ]V)) (A : P→L[ℝ](V→L[ℝ]V))
  (gamma : P→H) (hFamily : ∀x v,R x v=rho (gamma x) v)

include hFamily in
/-- Full native ambient tensor, not a formula only on basis vectors. -/
theorem nativeAngularWeights_original_imaginary (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (b : P) (v : V) :
    (inner ℂ (A b v) v).im=
      -∑i : Fin (Module.finrank ℂ V),nativeAngularWeight rho hc A i b*‖(e).repr v i‖^2 := by
  have hInner : inner ℂ (A b v) v=
      ∑i : Fin (Module.finrank ℂ V),(starRingEnd ℂ) (inner ℂ (e i) (A b v))*inner ℂ (e i) v := by
    rw [← OrthonormalBasis.sum_inner_mul_inner e (A b v) v]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [inner_conj_symm]
  rw [hInner,Complex.im_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [nativeAngularWeight_coordinate_derivative rho hc R A gamma hFamily hD hZero]
  rw [← OrthonormalBasis.repr_apply_apply]
  simpa only [neg_mul] using angularScalar_signed_imaginary _ _

include hFamily in
/-- Exact positive-Hamiltonian-sign calibration: H_b=1/2 B(A_bv,v)
becomes -1/2 sum actual-angular-rate_i(b)|z_i|². There is no 2pi or
integer-normalization claim until actual periods are separately proved. -/
theorem nativeAngularWeights_signed_quadratic (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (b : P) (v : V) :
    (1/2 : ℝ)*(inner ℂ (A b v) v).im=
      -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ V),nativeAngularWeight rho hc A i b*‖(e).repr v i‖^2 := by
  rw [nativeAngularWeights_original_imaginary rho hc R A gamma hFamily hD hZero]
  ring

include hFamily in
/-- Exact differential-kernel reduction. The remaining full-rank goal
is the ACTUAL infinitesimal representation kernel, not topological
faithfulness or a dimensional shortcut. -/
theorem nativeAngularWeights_zero_iff_infinitesimal_zero (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (b : P) :
    (∀i : Fin (Module.finrank ℂ V),nativeAngularWeight rho hc A i b=0) ↔ A b=0 := by
  constructor
  · intro hw
    apply ContinuousLinearMap.ext
    intro v
    apply (e).repr.injective
    ext i
    change (e).repr (A b v) i=(e).repr (0 : V) i
    rw [map_zero]
    change (e).repr (A b v) i=0
    rw [OrthonormalBasis.repr_apply_apply,
      nativeAngularWeight_coordinate_derivative rho hc R A gamma hFamily hD hZero,hw]
    simp
  · intro hA i
    change (inner ℂ (e i) (A b (e i))).im=0
    rw [hA]
    simp

end CannasHarness.Chapter28NativeSignedWeightQuadratic
