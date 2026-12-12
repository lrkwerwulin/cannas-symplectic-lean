import CannasHarness.Chapter28NativeHermitianCoreFromCompatible
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ComplexConjugate InnerProductSpace
namespace CannasHarness.Chapter28ActualNativeHermitianCharacter
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {H E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P:NativeCompatibleHermitianData E)

/-- These are actual eigenvalue coefficients read from the original
positive real form and its actual alternating companion on the
same unchanged line. No scalar choices need to be continuous. -/
def actualNativeLineEigenScalar (ρ:H→E→E) (v:E) (h:H) : ℂ :=
  ⟨P.B v (P.J (ρ h v))/P.B v (P.J v),P.B v (ρ h v)/P.B v (P.J v)⟩

theorem actualNativeLineEigenScalar_value (ρ:H→E→E) (v:E) (hv:v≠0) (h:H) (z:ℂ) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    ρ h v=z • v → actualNativeLineEigenScalar P ρ v h=z := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro hz
  rw [nativeJComplex_smul_formula] at hz
  have hp : P.B v (P.J v)≠0 := (P.compatible_positive v hv).ne'
  apply Complex.ext
  · change P.B v (P.J (ρ h v))/P.B v (P.J v)=z.re
    rw [hz,map_add,map_smul,map_smul,P.square_neg,map_add,map_smul,map_smul,map_neg,P.alternating v]
    simp [hp,smul_eq_mul]
  · change P.B v (ρ h v)/P.B v (P.J v)=z.im
    rw [hz,map_add,map_smul,map_smul,P.alternating v]
    simp [hp,smul_eq_mul]

/-- A unitary complex eigenvalue has unit norm, derived without
equating the old ambient norm to this actual Hermitian form. -/
theorem actualNativeLineEigenScalar_unitNorm (v w:E) (hv:v≠0) (z:ℂ) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    w=z • v → P.B w (P.J w)=P.B v (P.J v) → ‖z‖=1 := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro hEq hP
  have hp : P.B v (P.J v)≠0 := (P.compatible_positive v hv).ne'
  rw [hEq,nativeJComplex_smul_formula] at hP
  have hVJ : P.B (P.J v) v= -P.B v (P.J v) := (P.alternating.neg_eq v (P.J v)).symm
  simp only [map_add,map_smul,P.square_neg,map_neg,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    P.alternating v,P.alternating (P.J v),hVJ,mul_zero,zero_add,add_zero] at hP
  have hProd : Complex.normSq z * P.B v (P.J v)=1 * P.B v (P.J v) := by
    rw [Complex.normSq_apply,one_mul]
    calc
      _=z.re*(z.re*P.B v (P.J v))+z.im*(z.im*P.B v (P.J v)) := by ring
      _=P.B v (P.J v) := by linarith [hP]
  have he : Complex.normSq z=1 := (mul_right_cancel₀ hp) hProd
  rw [Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg z]

variable [TopologicalSpace H] [FiniteDimensional ℝ E]

/-- The spectral coefficient's continuity is in the original
finite-dimensional norm, through the literal action and linear
evaluation, not a substituted topology. -/
theorem actualNativeLineEigenScalar_continuous (ρ:H→E→E) (v:E)
    (hc:Continuous (fun h:H↦ρ h v)) :
    Continuous (actualNativeLineEigenScalar P ρ v) := by
  have hᵢ : Continuous (fun h:H↦P.B v (ρ h v)/P.B v (P.J v)) :=
    (((P.B v).continuous_of_finiteDimensional).comp hc).div_const _
  have hᵣ : Continuous (fun h:H↦P.B v (P.J (ρ h v))/P.B v (P.J v)) :=
    (((P.B v).continuous_of_finiteDimensional).comp (P.J.continuous_of_finiteDimensional.comp hc)).div_const _
  have he := (Complex.continuous_ofReal.comp hᵣ).add
    ((Complex.continuous_ofReal.comp hᵢ).mul (continuous_const : Continuous (fun _ : H↦Complex.I)))
  exact he.congr fun h↦Complex.re_add_im (actualNativeLineEigenScalar P ρ v h)

variable [Group H]

/-- The whole original group has a true continuous circle
character on any actual common nonzero complex eigenline. The
hypotheses concern the actual action, not a chosen phase, norm,
logarithm, or eigenspace dimension. -/
theorem exists_actualNativeHermitianLineCharacter (v:E) (hv:v≠0) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    ∀(Q:H→*(E≃ₗ[ℂ]E)),
      (∀h:H,∃z:ℂ,Q h v=z • v) →
      (∀h:H,P.B (Q h v) (P.J (Q h v))=P.B v (P.J v)) →
      Continuous (fun h:H↦Q h v) →
      ∃χ:H→ₜ*Circle, ∀h:H,Q h v=(χ h:ℂ) • v := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro Q hE hP hC
  let ρ : H→E→E := fun h x↦Q h x
  let a := actualNativeLineEigenScalar P ρ v
  have ha (h:H) : Q h v=a h • v := by
    obtain ⟨z,hz⟩ := hE h
    have he := actualNativeLineEigenScalar_value P ρ v hv h z hz
    change a h=z at he
    rw [he]
    exact hz
  have hn (h:H) : ‖a h‖=1 :=
    actualNativeLineEigenScalar_unitNorm P v (Q h v) hv (a h) (ha h) (hP h)
  have hone : a 1=1 := by
    apply smul_left_injective ℂ hv
    change a 1 • v=(1:ℂ) • v
    rw [←ha,map_one]
    exact (one_smul ℂ v).symm
  have hmul (h k:H) : a (h*k)=a h*a k := by
    apply smul_left_injective ℂ hv
    change a (h*k) • v=(a h*a k) • v
    rw [←ha,map_mul]
    change Q h (Q k v)=(a h*a k) • v
    rw [ha k,map_smul,ha h,smul_smul,mul_comm]
  let φ : H→ₜ*Circle :=
    { toFun:=fun h↦⟨a h,mem_sphere_zero_iff_norm.mpr (hn h)⟩
      map_one':=Circle.ext hone
      map_mul':=fun h k↦Circle.ext (hmul h k)
      continuous_toFun:=(actualNativeLineEigenScalar_continuous P ρ v hC).subtype_mk _ }
  exact ⟨φ,ha⟩

#print axioms actualNativeLineEigenScalar_value
#print axioms actualNativeLineEigenScalar_unitNorm
#print axioms exists_actualNativeHermitianLineCharacter
end CannasHarness.Chapter28ActualNativeHermitianCharacter
