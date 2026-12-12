import CannasHarness.Chapter29NativeKernelMomentDerivative
import CannasHarness.CodexAIGCChapter01Manifold

/-! Original complex-coordinate standard omega0 and the true signed
Hamiltonian identity for the UNCHANGED literal nu. Radian generators
are used; unit-period generators would multiply both sides by 2 pi. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
namespace CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

/-- Literal standard sum_i dx_i wedge dy_i on native complex coordinates,
bundled as an ACTUAL continuous real bilinear map. -/
def actualComplexStandardOmega : (s→ℂ)→L[ℝ]((s→ℂ)→L[ℝ]ℝ) :=
  ∑i,(((Complex.reCLM.comp (ContinuousLinearMap.proj i)).smulRight
      (Complex.imCLM.comp (ContinuousLinearMap.proj i)))-
    ((Complex.imCLM.comp (ContinuousLinearMap.proj i)).smulRight
      (Complex.reCLM.comp (ContinuousLinearMap.proj i))))

theorem actualComplexStandardOmega_value (u w : s→ℂ) :
    actualComplexStandardOmega s u w=∑i,((u i).re*(w i).im-(u i).im*(w i).re) := by
  simp [actualComplexStandardOmega]

theorem actualComplexStandardOmega_alternating (u : s→ℂ) :
    actualComplexStandardOmega s u u=0 := by
  rw [actualComplexStandardOmega_value]
  simp [mul_comm]

theorem actualComplexStandardOmega_skew (u w : s→ℂ) :
    actualComplexStandardOmega s u w= -actualComplexStandardOmega s w u := by
  rw [actualComplexStandardOmega_value,actualComplexStandardOmega_value,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Actual real/imaginary coordinates in the historical standard
Darboux model, with its unchanged positive dx wedge dy orientation. -/
def actualComplexDarbouxCoordinates (u : s→ℂ) : CannasHarness.Smooth.DarbouxModel (Fintype.card s) :=
  (WithLp.toLp 2 (fun i ↦ (u ((Fintype.equivFin s).symm i)).re),
    WithLp.toLp 2 (fun i ↦ (u ((Fintype.equivFin s).symm i)).im))

theorem actualComplexStandardOmega_original_calibration (u w : s→ℂ) :
    actualComplexStandardOmega s u w=CannasHarness.Smooth.standardFormValue
      (actualComplexDarbouxCoordinates s u) (actualComplexDarbouxCoordinates s w) := by
  rw [actualComplexStandardOmega_value]
  change (∑i,((u i).re*(w i).im-(u i).im*(w i).re))=
    ∑j,((u ((Fintype.equivFin s).symm j)).re*(w ((Fintype.equivFin s).symm j)).im-
      (w ((Fintype.equivFin s).symm j)).re*(u ((Fintype.equivFin s).symm j)).im)
  simpa only [mul_comm] using (Equiv.sum_comp (Fintype.equivFin s).symm
    (fun i : s ↦ (u i).re*(w i).im-(u i).im*(w i).re)).symm

theorem actualComplexStandardOmega_nondegenerate (u : s→ℂ)
    (hu : ∀w : s→ℂ,actualComplexStandardOmega s u w=0) : u=0 := by
  classical
  funext i
  have hr := hu (Pi.single i Complex.I)
  have hi := hu (Pi.single i 1)
  rw [actualComplexStandardOmega_value] at hr hi
  have hre : (u i).re=0 := by simpa [Pi.single_apply,apply_ite] using hr
  have him : (u i).im=0 := by simpa [Pi.single_apply,apply_ite] using hi
  exact Complex.ext hre him

/-- Fundamental vector for the literal diagonal radian circle action.
Its actual one-parameter subgroup realization is constructed separately. -/
def actualKernelFundamental (z : s→ℂ) :
    (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ](s→ℂ) :=
  ContinuousLinearMap.pi (fun i ↦ (actualKernelCoordinate Gamma normal s i).smulRight (Complex.I*z i))

theorem actualKernelFundamental_value (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (i : s) :
    actualKernelFundamental Gamma normal s z v i=(v.val i : ℂ)*Complex.I*z i := by
  simp [actualKernelFundamental,actualKernelCoordinate,Complex.real_smul,mul_assoc]

/-- Correct sign for the literal nu_i=c_i-|z_i|^2/2 and positive
standard omega0: i_(i*v*z) omega0 = d<nu,v>. -/
theorem actual_kernel_hamiltonian_identity (z w : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualComplexStandardOmega s (actualKernelFundamental Gamma normal s z v) w=
      actualKernelMomentDifferential Gamma normal s z w v := by
  rw [actualComplexStandardOmega_value,actualKernelMomentDifferential_value,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualKernelFundamental_value]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

/-- Native scalar Frechet derivative, not merely a formal pairing. -/
theorem actual_kernel_component_hasFDerivAt (bounds : I→ℝ) (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    HasFDerivAt (fun x : s→ℂ ↦ actualRestrictedKernelMoment Gamma normal bounds s x v)
      (actualComplexStandardOmega s (actualKernelFundamental Gamma normal s z v)) z := by
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (actualKernelMoment_hasFDerivAt Gamma normal bounds s z)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro w
  exact actual_kernel_hamiltonian_identity Gamma normal s z w v

/-- Kernel generators really lie in the level tangent candidate,
at EVERY ambient point; no regularity or free-action hypothesis. -/
theorem actual_kernel_fundamental_tangent (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualKernelMomentDifferential Gamma normal s z
      (actualKernelFundamental Gamma normal s z v)=0 := by
  ext a
  rw [actualKernelMomentDifferential_value]
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro i _
  rw [actualKernelFundamental_value]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end CannasHarness.Chapter29KernelHamiltonianTensor
