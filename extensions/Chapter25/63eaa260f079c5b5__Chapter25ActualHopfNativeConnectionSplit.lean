import CannasHarness.Chapter25ActualHopfNativeFibreDivision
import CannasHarness.Chapter25ActualHopfNativeVerticalKernel

/-! The actual original Hopf horizontal complements in Definition 25.2.
The real covector differentiates in the second point of the imaginary part of the
already verified native Hermitian phase scalar. It evaluates to 1 on
the original radian generator and is exactly invariant under the
original diagonal phase; its kernel complements the true ker dπ.
This file asserts the fibrewise complements, not bundled smoothness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "ITT" => ModelWithCorners.prod IT IT
local notation "IRT" => ModelWithCorners.prod IR IT

theorem actualHopfFibreScalar_rotate_both (g : RadianGroup) (z w : HopfS3) :
    actualHopfFibreScalar (rotate g z,rotate g w) = actualHopfFibreScalar (z,w) := by
  let u := actualHopfRadianUnitPhase g
  have hu : conj u.val * u.val = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,u.property,one_pow,Complex.ofReal_one]
  change conj ((rotate g z).val 0) * (rotate g w).val 0 +
    conj ((rotate g z).val 1) * (rotate g w).val 1 =
      conj (z.val 0) * w.val 0 + conj (z.val 1) * w.val 1
  simp only [rotate_coordinate]
  change conj (u.val * z.val 0) * (u.val * w.val 0) +
    conj (u.val * z.val 1) * (u.val * w.val 1) = _
  simp only [map_mul]
  calc
    _ = (conj u.val * u.val) * (conj (z.val 0) * w.val 0 + conj (z.val 1) * w.val 1) := by ring
    _ = _ := by rw [hu,one_mul]

def actualHopfConnectionPotential (z w : HopfS3) : ℝ :=
  (actualHopfFibreScalar (z,w)).im

theorem actualHopfConnectionPotential_joint_contMDiff :
    ContMDiff ITT IR ∞ (Function.uncurry actualHopfConnectionPotential) :=
  Complex.imCLM.contMDiff.comp actualHopfFibreScalar_contMDiff

theorem actualHopfConnectionPotential_contMDiff (z : HopfS3) :
    ContMDiff IT IR ∞ (actualHopfConnectionPotential z) :=
  actualHopfConnectionPotential_joint_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- No angle or alternate sphere model is used: the derivative is in the
second point of the actual original S³, at the actual same point. -/
def actualHopfConnection (z : HopfS3) : TangentSpace IT z →L[ℝ] ℝ :=
  mfderiv IT IR (actualHopfConnectionPotential z) z

private theorem actualHopfConnectionPotential_orbit_formula (z : HopfS3) :
    actualHopfConnectionPotential z ∘ actualHopfRadianOrbit z =
      fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I)).im := by
  funext t
  change (actualHopfFibreScalar (z,rotate (Multiplicative.ofAdd (t : Radian)) z)).im = _
  rw [actualHopfFibreScalar_on_rotate,actualHopfRadianUnitPhase_on_real]

private theorem actualHopfConnectionPotential_orbit_hasFDerivAt (z : HopfS3) :
    HasFDerivAt (actualHopfConnectionPotential z ∘ actualHopfRadianOrbit z)
      (ContinuousLinearMap.id ℝ ℝ) 0 := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h₀ : HasFDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) L 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := 0)).mul_const Complex.I
  have hx : HasFDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) L 0 := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] using h₀.cexp
  have hL : Complex.imCLM.comp L = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    change (Complex.I * (t : ℂ)).im = t
    simp [Complex.mul_im]
  rw [actualHopfConnectionPotential_orbit_formula,← hL]
  exact Complex.imCLM.hasFDerivAt.comp 0 hx

theorem actualHopfConnection_generator_one (z : HopfS3) :
    actualHopfConnection z (actualHopfVerticalGenerator z) = 1 := by
  have hF : MDifferentiableAt IT IR (actualHopfConnectionPotential z) z :=
    (actualHopfConnectionPotential_contMDiff z).mdifferentiableAt (by simp)
  have hO : MDifferentiableAt IR IT (actualHopfRadianOrbit z) 0 :=
    (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) hF hO (actualHopfRadianOrbit_zero z) (1 : ℝ)
  change mfderiv IR IR (actualHopfConnectionPotential z ∘ actualHopfRadianOrbit z) 0 (1 : ℝ) =
    actualHopfConnection z (actualHopfVerticalGenerator z) at h
  rw [mfderiv_eq_fderiv,(actualHopfConnectionPotential_orbit_hasFDerivAt z).fderiv] at h
  exact h.symm

theorem actualHopfConnection_rotate_contMDiff (g : RadianGroup) :
    ContMDiff IT IT ∞ (rotate g) :=
  actualHopfRotate_joint_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

theorem actualHopfConnection_fixed_phase_invariant (g : RadianGroup) (z : HopfS3)
    (v : TangentSpace IT z) :
    actualHopfConnection (rotate g z) (mfderiv IT IT (rotate g) z v) = actualHopfConnection z v := by
  have hF : MDifferentiableAt IT IR (actualHopfConnectionPotential (rotate g z)) (rotate g z) :=
    (actualHopfConnectionPotential_contMDiff _).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IT IT (rotate g) z :=
    (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply z hF hg v
  have he : actualHopfConnectionPotential (rotate g z) ∘ rotate g = actualHopfConnectionPotential z :=
    funext (fun w => congrArg Complex.im (actualHopfFibreScalar_rotate_both g z w))
  rw [he] at h
  exact h.symm

def actualHopfHorizontal (z : HopfS3) : Submodule ℝ (TangentSpace IT z) :=
  (actualHopfConnection z).ker

theorem actualHopfHorizontal_fixed_phase (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z) :
    mfderiv IT IT (rotate g) z v ∈ actualHopfHorizontal (rotate g z) ↔
      v ∈ actualHopfHorizontal z := by
  change actualHopfConnection (rotate g z) (mfderiv IT IT (rotate g) z v) = 0 ↔
    actualHopfConnection z v = 0
  rw [actualHopfConnection_fixed_phase_invariant]

/-- The genuine horizontal component is obtained by removing the
actual radian orbit component; these are actual tangent vectors. -/
def actualHopfHorizontalProjection (z : HopfS3) : TangentSpace IT z →L[ℝ] TangentSpace IT z :=
  ContinuousLinearMap.id ℝ (TangentSpace IT z) -
    (actualHopfConnection z).smulRight (actualHopfVerticalGenerator z)

theorem actualHopfHorizontalProjection_apply (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfHorizontalProjection z v =
      v - actualHopfConnection z v • actualHopfVerticalGenerator z := rfl

theorem actualHopfHorizontalProjection_mem (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfHorizontalProjection z v ∈ actualHopfHorizontal z := by
  change actualHopfConnection z (actualHopfHorizontalProjection z v) = 0
  rw [actualHopfHorizontalProjection_apply,map_sub,map_smul,actualHopfConnection_generator_one,
    smul_eq_mul,mul_one,sub_self]

theorem actualHopfHorizontalProjection_vertical_remainder (z : HopfS3) (v : TangentSpace IT z) :
    v - actualHopfHorizontalProjection z v ∈ (mfderiv IT IB actualHopfRound z).ker := by
  rw [actualHopfHorizontalProjection_apply,sub_sub_cancel]
  change mfderiv IT IB actualHopfRound z
    (actualHopfConnection z v • actualHopfVerticalGenerator z) = 0
  rw [map_smul,actualHopfVerticalGenerator_in_kernel,smul_zero]

theorem actualHopfHorizontal_isCompl_vertical (z : HopfS3) :
    IsCompl (mfderiv IT IB actualHopfRound z).ker (actualHopfHorizontal z) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hV hH
    rw [actualHopfRound_mfderiv_kernel] at hV
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hV
    have h₀ : actualHopfConnection z v = 0 := hH
    rw [← hs,map_smul,actualHopfConnection_generator_one,smul_eq_mul,mul_one] at h₀
    rw [← hs,h₀,zero_smul]
  · rw [codisjoint_iff_le_sup]
    intro v _
    have h₁ := actualHopfHorizontalProjection_vertical_remainder z v
    have h₂ := actualHopfHorizontalProjection_mem z v
    have h₃ := Submodule.add_mem_sup h₁ h₂
    rw [sub_add_cancel] at h₃
    exact h₃

#print axioms actualHopfFibreScalar_rotate_both
#print axioms actualHopfConnectionPotential_joint_contMDiff
#print axioms actualHopfConnection_generator_one
#print axioms actualHopfConnection_fixed_phase_invariant
#print axioms actualHopfHorizontal_fixed_phase
#print axioms actualHopfHorizontalProjection_mem
#print axioms actualHopfHorizontalProjection_vertical_remainder
#print axioms actualHopfHorizontal_isCompl_vertical
end CannasHarness.Chapter25ActualHopfNativeConnectionSplit
