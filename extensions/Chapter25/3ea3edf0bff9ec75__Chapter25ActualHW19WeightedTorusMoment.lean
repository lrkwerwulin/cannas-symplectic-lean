import CannasHarness.Chapter25ActualHW19TorusWeightOrbit

/-! Exact coordinate formula and native Hamiltonian/equivariance
equations for Cannas Homework 19 (2), including arbitrary constants. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff BigOperators CannasHarness.Smooth.Ch25HW19Weights
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]
local notation "V" => (K → ℂ)
local notation "U" => (K → ℝ)
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualWeightedMomentCoordinate (k : K → ℤ) (c : U) (z : V) (i : K) : ℝ :=
  (-(k i : ℝ) / 2) * Complex.normSq (z i) + c i

/-- Pairing the printed vector with actual radian tangent coordinates
gives an honest covector on the real native Lie tangent space. -/
def actualWeightedTorusMoment (k : K → ℤ) (c : U) (z : V) : B →L[ℝ] ℝ :=
  ∑ i : K, actualWeightedMomentCoordinate k c z i •
    (ContinuousLinearMap.proj i).comp (actualBookRadianCoords K)

theorem actualWeightedTorusMoment_apply (k : K → ℤ) (c : U) (z : V) (X : B) :
    actualWeightedTorusMoment k c z X =
      ∑ i : K, actualWeightedMomentCoordinate k c z i * actualBookRadianCoords K X i := by
  simp only [actualWeightedTorusMoment, _root_.sum_apply,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

theorem actualWeightedMomentCoordinate_contDiff (k : K → ℤ) (c : U) (i : K) :
    ContDiff ℝ ∞ (fun z : V => actualWeightedMomentCoordinate k c z i) := by
  let r := realCoordinate i
  let m := imaginaryCoordinate i
  have h : ContDiff ℝ ∞ (fun z : V => r z * r z + m z * m z) :=
    (r.contDiff.mul r.contDiff).add (m.contDiff.mul m.contDiff)
  change ContDiff ℝ ∞ (fun z : V => (-(k i : ℝ) / 2) * Complex.normSq (z i) + c i)
  simp only [Complex.normSq_apply]
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : V => -(k i : ℝ) / 2)).mul h).add
    contDiff_const

theorem actualWeightedTorusMoment_smooth (k : K → ℤ) (c : U) :
    ContMDiff IV 𝓘(ℝ,B →L[ℝ] ℝ) ∞ (actualWeightedTorusMoment k c) := by
  apply ContDiff.contMDiff
  exact ContDiff.sum (s := Finset.univ) fun i _ =>
    (actualWeightedMomentCoordinate_contDiff k c i).smul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : V =>
        (ContinuousLinearMap.proj i).comp (actualBookRadianCoords K)))

/-- The actual real differential of squared complex radius along one coordinate. -/
def normSqCoordinateDifferential (z : V) (i : K) : V →L[ℝ] ℝ :=
  let r := realCoordinate i
  let m := imaginaryCoordinate i
  (r z • r + r z • r) + (m z • m + m z • m)

theorem normSqCoordinate_hasFDerivAt (z : V) (i : K) :
    HasFDerivAt (fun w : V => Complex.normSq (w i)) (normSqCoordinateDifferential z i) z := by
  let r := realCoordinate i
  let m := imaginaryCoordinate i
  have h := (r.hasFDerivAt (x := z)).mul (r.hasFDerivAt (x := z))
  have e := (m.hasFDerivAt (x := z)).mul (m.hasFDerivAt (x := z))
  change HasFDerivAt ((r : V → ℝ) * (r : V → ℝ) + (m : V → ℝ) * (m : V → ℝ))
    ((r z • r + r z • r) + (m z • m + m z • m)) z
  exact h.add e

omit [Fintype K] in
theorem normSqCoordinateDifferential_apply (z u : V) (i : K) :
    normSqCoordinateDifferential z i u =
      2 * ((z i).re * (u i).re + (z i).im * (u i).im) := by
  simp only [normSqCoordinateDifferential, _root_.add_apply,
    _root_.smul_apply, realCoordinate, imaginaryCoordinate,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

def weightedMomentDifferential (k : K → ℤ) (z : V) (X : B) : V →L[ℝ] ℝ :=
  ∑ i : K, (actualBookRadianCoords K X i) •
    ((-(k i : ℝ) / 2) • normSqCoordinateDifferential z i)

theorem actualWeightedTorusMoment_hasFDerivAt (k : K → ℤ) (c : U) (z : V) (X : B) :
    HasFDerivAt (fun u : V => actualWeightedTorusMoment k c u X)
      (weightedMomentDifferential k z X) z := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((((normSqCoordinate_hasFDerivAt z i).const_mul (-(k i : ℝ) / 2)).add_const (c i)).mul_const
      (actualBookRadianCoords K X i))
  have he : (fun u : V => actualWeightedTorusMoment k c u X) =
      (fun u : V => ∑ i : K,
        actualWeightedMomentCoordinate k c u i * actualBookRadianCoords K X i) :=
    funext (fun u => actualWeightedTorusMoment_apply k c u X)
  rw [he]
  exact h

theorem actualWeightedTorusMoment_hamiltonian_equation (k : K → ℤ) (c : U)
    (X : B) (z u : V) :
    mfderiv IV IR (fun q : V => actualWeightedTorusMoment k c q X) z u =
      Form.eval₂ (actualComplexStandardSymplectic K).form z
        ((actualWeightedTorusAction k).fundamental X z) u := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (fun q : V => actualWeightedTorusMoment k c q X) z : V →L[ℝ] ℝ) u = _
  rw [(actualWeightedTorusMoment_hasFDerivAt k c z X).fderiv,
    actualComplexStandardSymplectic_eval,actualWeightedTorusFundamental]
  simp only [weightedMomentDifferential, _root_.sum_apply,
    _root_.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  erw [normSqCoordinateDifferential_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem actualWeightedTorusMoment_equivariant (k : K → ℤ) (c : U)
    (g : T) (z : V) (X : B) :
    actualWeightedTorusMoment k c ((actualWeightedTorusAction k).action g z) X =
      actualWeightedTorusMoment k c z (adjointAtOne (D := B) g⁻¹ X) := by
  have hnorm (i : K) :
      Complex.normSq ((actualWeightedTorusAction k).action g z i) =
        Complex.normSq (z i) := by
    change Complex.normSq (actualWeightedLinear k g z i) = _
    rw [actualWeightedLinear_apply,Complex.normSq_mul,Circle.normSq_coe,one_mul]
  simp only [actualWeightedTorusAdjoint_id, actualWeightedTorusMoment_apply,
    actualWeightedMomentCoordinate,hnorm]

/-- Homework 19 (2), with the literal coordinate torus, every integer
weight and the arbitrary additive constant in the printed formula. -/
theorem actualWeightedTorusMoment_isMomentMap (k : K → ℤ) (c : U) :
    IsMomentMap (actualWeightedTorusAction k) (actualComplexStandardSymplectic K)
      (actualWeightedTorusMoment k c) :=
  ⟨actualWeightedTorusMoment_smooth k c,
    actualWeightedTorusMoment_hamiltonian_equation k c,
    actualWeightedTorusMoment_equivariant k c⟩

theorem actualWeightedTorusAction_isHamiltonian (k : K → ℤ) (c : U) :
    (actualWeightedTorusAction k).IsHamiltonian (actualComplexStandardSymplectic K) :=
  ⟨actualWeightedTorusAction_isSymplectic k, _, actualWeightedTorusMoment_isMomentMap k c⟩

#print axioms actualWeightedTorusMoment_apply
#print axioms actualWeightedTorusMoment_smooth
#print axioms normSqCoordinate_hasFDerivAt
#print axioms actualWeightedTorusMoment_hasFDerivAt
#print axioms actualWeightedTorusMoment_hamiltonian_equation
#print axioms actualWeightedTorusMoment_equivariant
#print axioms actualWeightedTorusMoment_isMomentMap
#print axioms actualWeightedTorusAction_isHamiltonian
end CannasHarness.Smooth.Ch25HW19Weights
