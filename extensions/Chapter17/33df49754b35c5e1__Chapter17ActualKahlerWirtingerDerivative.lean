import CannasHarness.Chapter17ActualKahlerRealTypeEleven

/-! The two actual components of a real Fréchet derivative in the
original finite complex chart model. These are the explicit Wirtinger
operators, using the same coordinate basis and tangent J as the form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17KahlerSeparate
open Ch17ActualKahlerChart Ch17ActualKahlerProduct Chapter14ActualComplexification

variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

theorem kahlerLocalJ_sq (v : V) : J (J v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

def kahlerDzPart (D : V →L[ℝ] ℂ) : V →L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (D - (modelJ ℂ).comp (D.comp J))

def kahlerDbarPart (D : V →L[ℝ] ℂ) : V →L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (D + (modelJ ℂ).comp (D.comp J))

theorem kahlerDzPart_value (D : V →L[ℝ] ℂ) (u : V) :
    kahlerDzPart D u = (1 / 2 : ℂ) * (D u - Complex.I * D (J u)) := rfl

theorem kahlerDbarPart_value (D : V →L[ℝ] ℂ) (u : V) :
    kahlerDbarPart D u = (1 / 2 : ℂ) * (D u + Complex.I * D (J u)) := rfl

theorem kahler_dz_dbar_sum (D : V →L[ℝ] ℂ) (u : V) :
    kahlerDzPart D u + kahlerDbarPart D u = D u := by
  rw [kahlerDzPart_value,kahlerDbarPart_value]
  ring

theorem kahlerDzPart_eigen (D : V →L[ℝ] ℂ) (u : V) :
    kahlerDzPart D (J u) = Complex.I * kahlerDzPart D u := by
  rw [kahlerDzPart_value,kahlerDzPart_value,kahlerLocalJ_sq,map_neg]
  let a := D (J u)
  let b := D u
  change (1/2:ℂ) * (a - Complex.I * -b) = Complex.I * ((1/2:ℂ) * (b - Complex.I * a))
  calc
    _ = Complex.I * ((1/2:ℂ) * (b - Complex.I * a)) +
        (1/2:ℂ) * (Complex.I * Complex.I + 1) * a := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem kahlerDbarPart_eigen (D : V →L[ℝ] ℂ) (u : V) :
    kahlerDbarPart D (J u) = -Complex.I * kahlerDbarPart D u := by
  rw [kahlerDbarPart_value,kahlerDbarPart_value,kahlerLocalJ_sq,map_neg]
  let a := D (J u)
  let b := D u
  change (1/2:ℂ) * (a + Complex.I * -b) = -Complex.I * ((1/2:ℂ) * (b + Complex.I * a))
  calc
    _ = -Complex.I * ((1/2:ℂ) * (b + Complex.I * a)) +
        (1/2:ℂ) * (Complex.I * Complex.I + 1) * a := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem kahler_eigen_direction_scalar (L : V →L[ℝ] ℂ) (mu : ℂ)
    (h : ∀ u : V, L (J u) = mu * L u) (c : ℂ) (u : V) :
    L (c • u) = ((c.re : ℂ) + (c.im : ℂ) * mu) * L u := by
  have ho (r : ℝ) (w : V) : (r : ℂ) • w = r • w := by
    change (algebraMap ℝ ℂ r) • w = r • w
    exact algebraMap_smul ℂ r w
  have hs : c • u = c.re • u + c.im • (J u) := calc
    c • u = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • u :=
      congrArg (fun b : ℂ => b • u) (Complex.re_add_im c).symm
    _ = _ := by rw [add_smul,mul_smul,ho,ho]; rfl
  rw [hs,map_add,map_smul,map_smul,h,Complex.real_smul,Complex.real_smul]
  ring

theorem kahlerDzPart_smul (D : V →L[ℝ] ℂ) (c : ℂ) (u : V) :
    kahlerDzPart D (c • u) = c * kahlerDzPart D u := by
  rw [kahler_eigen_direction_scalar (kahlerDzPart D) Complex.I (kahlerDzPart_eigen D),
    Complex.re_add_im]

theorem kahlerDbarPart_smul (D : V →L[ℝ] ℂ) (c : ℂ) (u : V) :
    kahlerDbarPart D (c • u) = conj c * kahlerDbarPart D u := by
  rw [kahler_eigen_direction_scalar (kahlerDbarPart D) (-Complex.I) (kahlerDbarPart_eigen D)]
  have h : (c.re : ℂ) + (c.im : ℂ) * (-Complex.I) = conj c := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [h]

theorem kahler_dz_along_actual_coordinates (f : V → ℂ) (z u : V) :
    kahlerDzPart (fderiv ℝ f z) u =
      ∑ j, u j * ((1/2:ℂ) * (fderiv ℝ f z (kahlerCoordinate j) -
        Complex.I * fderiv ℝ f z (J (kahlerCoordinate j)))) := by
  let D := fderiv ℝ f z
  let P := kahlerDzPart D
  have h : P u = P (∑ j, u j • kahlerCoordinate j) := congrArg P (kahlerCoordinate_expand u)
  rw [map_sum] at h
  dsimp only [P] at h
  simp only [kahlerDzPart_smul] at h
  simpa only [kahlerDzPart_value,D] using h

theorem kahler_dbar_along_actual_coordinates (f : V → ℂ) (z u : V) :
    kahlerDbarPart (fderiv ℝ f z) u =
      ∑ j, conj (u j) * ((1/2:ℂ) * (fderiv ℝ f z (kahlerCoordinate j) +
        Complex.I * fderiv ℝ f z (J (kahlerCoordinate j)))) := by
  let D := fderiv ℝ f z
  let P := kahlerDbarPart D
  have h : P u = P (∑ j, u j • kahlerCoordinate j) := congrArg P (kahlerCoordinate_expand u)
  rw [map_sum] at h
  dsimp only [P] at h
  simp only [kahlerDbarPart_smul] at h
  simpa only [kahlerDbarPart_value,D] using h

def kahlerNativeDzOfDerivative (D : V →L[ℝ] ℂ) : NativeCotangentType V J Complex.I :=
  kahlerSignedNativeCovector (kahlerDzPart D) (kahlerDzPart_eigen D)

def kahlerNativeDbarOfDerivative (D : V →L[ℝ] ℂ) : NativeCotangentType V J (-Complex.I) :=
  kahlerSignedNativeCovector (kahlerDbarPart D) (kahlerDbarPart_eigen D)

theorem kahlerNativeDzOfDerivative_value (D : V →L[ℝ] ℂ) (u : V) :
    cxNativeCotangentCompare V (kahlerNativeDzOfDerivative D : NativeComplexCotangent V)
        (realLift V u) = kahlerDzPart D u :=
  kahlerSignedNativeCovector_eval_real _ _ u

theorem kahlerNativeDbarOfDerivative_value (D : V →L[ℝ] ℂ) (u : V) :
    cxNativeCotangentCompare V (kahlerNativeDbarOfDerivative D : NativeComplexCotangent V)
        (realLift V u) = kahlerDbarPart D u :=
  kahlerSignedNativeCovector_eval_real _ _ u

#print axioms kahlerLocalJ_sq
#print axioms kahlerDzPart_value
#print axioms kahlerDbarPart_value
#print axioms kahler_dz_dbar_sum
#print axioms kahlerDzPart_eigen
#print axioms kahlerDbarPart_eigen
#print axioms kahler_eigen_direction_scalar
#print axioms kahlerDzPart_smul
#print axioms kahlerDbarPart_smul
#print axioms kahler_dz_along_actual_coordinates
#print axioms kahler_dbar_along_actual_coordinates
#print axioms kahlerNativeDzOfDerivative_value
#print axioms kahlerNativeDbarOfDerivative_value

end CannasHarness.Ch17KahlerSeparate
