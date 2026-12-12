import CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-! True derivatives of actual unitary character families on a real
native parameter space. No infinitesimal weight/eigenvalue is supplied;
angular coefficients are the actual Rayleigh derivatives. Their full
rank/injectivity is deliberately NOT inferred from topological faithfulness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace
namespace CannasHarness.Chapter28NativeRayleighAngularJets
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
variable {H V P : Type*} [Group H] [TopologicalSpace H] [IsMulCommutative H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (rho : H→*(V≃ₗᵢ[ℂ]V)) (hc : ∀v : V,Continuous (fun h : H ↦ rho h v))
local notation "e" => nativeTrueCharacterOrthonormalBasis rho hc
variable (R : P→(V→L[ℝ]V)) (A : P→L[ℝ](V→L[ℝ]V))

def nativeRayleighCharacterValue (i : Fin (Module.finrank ℂ V)) (x : P) : ℂ :=
  inner ℂ (e i) (R x (e i))

def nativeRayleighCharacterJet (i : Fin (Module.finrank ℂ V)) : P→L[ℝ]ℂ :=
  ((innerSL ℂ (e i)).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℝ V (e i)).comp A)

/-- Actual real angular rate, not a period-normalized integer weight. -/
def nativeAngularWeight (i : Fin (Module.finrank ℂ V)) : P→L[ℝ]ℝ :=
  Complex.imCLM.comp (nativeRayleighCharacterJet rho hc A i)

theorem nativeRayleighCharacterJet_eval (i : Fin (Module.finrank ℂ V)) (b : P) :
    nativeRayleighCharacterJet rho hc A i b=inner ℂ (e i) (A b (e i)) := rfl

theorem nativeRayleighCharacterValue_hasFDerivAt (hD : HasFDerivAt R A 0)
    (i : Fin (Module.finrank ℂ V)) :
    HasFDerivAt (nativeRayleighCharacterValue rho hc R i)
      (nativeRayleighCharacterJet rho hc A i) 0 :=
  ((innerSL ℂ (e i)).restrictScalars ℝ).hasFDerivAt.comp 0
    ((ContinuousLinearMap.apply ℝ V (e i)).hasFDerivAt.comp 0 hD)

theorem nativeRayleighCharacterValue_smoothOn (U : Set P)
    (hR : ContDiffOn ℝ ∞ R U) (i : Fin (Module.finrank ℂ V)) :
    ContDiffOn ℝ ∞ (nativeRayleighCharacterValue rho hc R i) U :=
  ((innerSL ℂ (e i)).restrictScalars ℝ).contDiff.comp_contDiffOn
    (hR.clm_apply contDiffOn_const)

variable (gamma : P→H) (hFamily : ∀x v,R x v=rho (gamma x) v)

omit [IsScalarTower ℝ ℂ V] [NormedAddCommGroup P] [NormedSpace ℝ P] in
include hFamily in
/-- The smooth Rayleigh formula is the value of the ACTUAL continuous
character along the genuine subgroup-valued native family. -/
theorem nativeRayleighCharacterValue_actual (i : Fin (Module.finrank ℂ V)) (x : P) :
    nativeRayleighCharacterValue rho hc R i x=(nativeOrthonormalCharacter rho hc i (gamma x) : ℂ) := by
  unfold nativeRayleighCharacterValue
  rw [hFamily,nativeTrueCharacterOrthonormalBasis_action,inner_smul_right,OrthonormalBasis.inner_eq_one,mul_one]

include hFamily in
/-- No imaginary-rate assumption: it follows by differentiating true
unitarity at the actual identity family value. -/
theorem nativeRayleighCharacterJet_re_zero (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (i : Fin (Module.finrank ℂ V)) (b : P) :
    (nativeRayleighCharacterJet rho hc A i b).re=0 := by
  have hV := (ContinuousLinearMap.apply ℝ V (e i)).hasFDerivAt.comp 0 hD
  have hI := hV.inner ℂ hV
  have hEq : (fun x ↦ inner ℂ (R x (e i)) (R x (e i)))=(fun _ : P ↦ inner ℂ (e i) (e i)) := by
    funext x
    rw [hFamily]
    exact (rho (gamma x)).inner_map_map _ _
  have hJ := hI.fderiv
  change fderiv ℝ (fun x ↦ inner ℂ (R x (e i)) (R x (e i))) 0=_ at hJ
  rw [hEq,(hasFDerivAt_const (inner ℂ (e i) (e i)) (0 : P)).fderiv] at hJ
  have hEval := congrArg (fun L : P→L[ℝ]ℂ ↦ L b) hJ
  have hz : R 0 (e i)=e i := by rw [hFamily,hZero,map_one];rfl
  change 0=inner ℂ (R 0 (e i)) (A b (e i))+inner ℂ (A b (e i)) (R 0 (e i)) at hEval
  rw [hz] at hEval
  have hr := congrArg Complex.re hEval
  change (0 : ℝ)= (inner ℂ (e i) (A b (e i))).re+(inner ℂ (A b (e i)) (e i)).re at hr
  have hs : (inner ℂ (A b (e i)) (e i)).re=(inner ℂ (e i) (A b (e i))).re :=
    inner_re_symm (𝕜 := ℂ) (A b (e i)) (e i)
  change (inner ℂ (e i) (A b (e i))).re=0
  linarith

include hFamily in
theorem nativeRayleighCharacterJet_pure_imaginary (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (i : Fin (Module.finrank ℂ V)) (b : P) :
    nativeRayleighCharacterJet rho hc A i b=Complex.I*(nativeAngularWeight rho hc A i b : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_self] using nativeRayleighCharacterJet_re_zero rho hc R A gamma hFamily hD hZero i b
  · simp [nativeAngularWeight,Complex.mul_im]

include hFamily in
/-- Exact diagonal native derivative on EVERY vector, not only its
basis entries; no infinitesimal diagonal model is assumed. -/
theorem nativeAngularWeight_coordinate_derivative (hD : HasFDerivAt R A 0)
    (hZero : gamma 0=1) (i : Fin (Module.finrank ℂ V)) (b : P) (v : V) :
    inner ℂ (e i) (A b v)=Complex.I*(nativeAngularWeight rho hc A i b : ℂ)*inner ℂ (e i) v := by
  have hL := ((innerSL ℂ (e i)).restrictScalars ℝ).hasFDerivAt.comp 0
    ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp 0 hD)
  have hR := (nativeRayleighCharacterValue_hasFDerivAt rho hc R A hD i).mul_const (inner ℂ (e i) v)
  have hEq : (fun x ↦ inner ℂ (e i) (R x v))=
      (fun x ↦ nativeRayleighCharacterValue rho hc R i x*inner ℂ (e i) v) := by
    funext x
    rw [nativeRayleighCharacterValue_actual rho hc R gamma hFamily]
    have h := nativeOrthonormalCoordinates_action rho hc (gamma x) v i
    simpa only [hFamily,OrthonormalBasis.repr_apply_apply] using h
  have hj := hL.fderiv
  change fderiv ℝ (fun x ↦ inner ℂ (e i) (R x v)) 0=_ at hj
  rw [hEq,hR.fderiv] at hj
  have he := congrArg (fun L : P→L[ℝ]ℂ ↦ L b) hj
  change inner ℂ (e i) v*nativeRayleighCharacterJet rho hc A i b=inner ℂ (e i) (A b v) at he
  rw [mul_comm,nativeRayleighCharacterJet_pure_imaginary rho hc R A gamma hFamily hD hZero] at he
  exact he.symm

end CannasHarness.Chapter28NativeRayleighAngularJets
