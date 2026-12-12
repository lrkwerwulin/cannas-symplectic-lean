import CannasHarness.Chapter30ActualBookCircleFundamental
import CannasHarness.Chapter30NativeCoefficientFormCalculus
import CannasHarness.Chapter30NativeCouplingContraction
import Mathlib.Analysis.Normed.Operator.Mul

/-! Exact book normalization of connection and curvature. The
positive period-one orbit jet is actual, the coefficient 2πi
is literal, and the exterior derivative and projection use the
given native smooth structures. The resulting signed real
representative is established without assuming an integral
Chern--Weil or Čech comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

/-- Coefficient inclusion using the actual imaginary generator. -/
def actualBookImaginaryCoefficient : ℝ→L[ℝ]ℂ :=
  ContinuousLinearMap.toSpanSingleton ℝ actualBookCircleImaginaryConstant

/-- The book's Chern--Weil coefficient i/(2π) on the complex
curvature, regarded as a real continuous linear coefficient map. -/
def actualBookChernWeight : ℂ→L[ℝ]ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (Complex.I / ((2*Real.pi:ℝ):ℂ))

theorem actual_book_imaginary_coefficient_apply (x : ℝ) :
    actualBookImaginaryCoefficient x=((x:ℂ)*actualBookCircleImaginaryConstant) := rfl

theorem actual_book_chern_weight_imaginary_sign :
    actualBookChernWeight.comp actualBookImaginaryCoefficient=-Complex.ofRealCLM := by
  let a : ℂ := ((2*Real.pi:ℝ):ℂ)
  have ha : a≠0 := by
    have h : (2:ℝ)*Real.pi≠0 := by positivity
    change ((2*Real.pi:ℝ):ℂ)≠0
    exact_mod_cast h
  have hI : (Complex.I/a)*(a*Complex.I)=(-1:ℂ) := by
    calc
      (Complex.I/a)*(a*Complex.I)=((Complex.I/a)*a)*Complex.I := by ring
      _=Complex.I*Complex.I := by rw [div_mul_cancel₀ _ ha]
      _=(-1:ℂ) := Complex.I_mul_I
  apply ContinuousLinearMap.ext
  intro x
  change (Complex.I/a)*((x:ℂ)*(a*Complex.I))=-(x:ℂ)
  calc
    _=(x:ℂ)*((Complex.I/a)*(a*Complex.I)) := by ring
    _=-(x:ℂ) := by rw [hI,mul_neg,mul_one]

section Forms
variable {F H Z B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,F)

/-- The true imaginary-valued normalized connection A=2πiα. -/
def actualBookImaginaryConnection (α : Form F Z 1) : NativeCoeffForm F Z ℂ 1 :=
  nativeCoeffMap actualBookImaginaryCoefficient α

/-- The true imaginary-valued curvature B=2πiβ on the base. -/
def actualBookImaginaryCurvature (β : Form H B 2) : NativeCoeffForm H B ℂ 2 :=
  nativeCoeffMap actualBookImaginaryCoefficient β

/-- The coefficient transformation really returns a purely
imaginary form, not a free complex form whose real part could vary. -/
theorem actual_book_imaginary_coeff_has_zero_real_part {k : ℕ} (α : Form F Z k)
    (z : Z) (v : Fin k→TangentSpace IZ z) :
    (nativeCoeffMap actualBookImaginaryCoefficient α z v).re=0 := by
  change (actualBookImaginaryCoefficient (α z v)).re=0
  rw [actual_book_imaginary_coefficient_apply]
  simp [actualBookCircleImaginaryConstant,Complex.mul_re]

section Connection

/-- For the stock principal circle action one can use precisely the
literal period-one velocity expected by the historical Chern API.
The converted connection is smooth, invariant, and evaluates to
2πi on that actual positive generator. -/
theorem actual_book_imaginary_connection_calibrated
    (φ : SmoothAction StockCircleModel Circle F Z) (α : Form F Z 1)
    (hs : α.IsSmooth)
    (hi : ∀ g, (Form.pullback (φ.action g) α : Form F Z 1)=α)
    (hn : ∀ z, Form.eval₁ α z (φ.fundamental actualBookCircleGenerator z)=1) :
    nativeCoeffIsSmooth (actualBookImaginaryConnection α) ∧
      (∀ g, nativeCoeffPullback (φ.action g) (actualBookImaginaryConnection α)=
        actualBookImaginaryConnection α) ∧
      ∀ z, actualBookImaginaryConnection α z
        ![(show ℝ→L[ℝ] F from mfderiv IR IZ (fun t : ℝ => φ.action (actualBookCircleExp t) z) 0) 1]=
          actualBookCircleImaginaryConstant := by
  refine ⟨native_coeff_map_smooth _ _ hs,?_,?_⟩
  · intro g
    change nativeCoeffPullback (φ.action g) (nativeCoeffMap actualBookImaginaryCoefficient α)=
      nativeCoeffMap actualBookImaginaryCoefficient α
    rw [←native_coeff_map_pullback,show nativeCoeffPullback (φ.action g) α=
      (Form.pullback (φ.action g) α : Form F Z 1) from rfl,hi]
  · intro z
    rw [actual_book_circle_fundamental_is_period_one_orbit_jet φ z]
    change actualBookImaginaryCoefficient (Form.eval₁ α z
      (φ.fundamental actualBookCircleGenerator z))=_
    rw [hn]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ actualBookCircleImaginaryConstant

end Connection

/-- If β is the genuine curvature of the real normalized
connection, then the complex-valued curvature satisfies the
genuine equation dA=π*B. The signed Chern--Weil representative
is exactly the real form −β, embedded in complex coefficients. -/
theorem actual_book_curvature_and_signed_representative
    (π : Z→B) (α : Form F Z 1) (β : Form H B 2)
    (hs : α.IsSmooth) (hβs : β.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α) :
    nativeCoeffIsSmooth (actualBookImaginaryCurvature β) ∧
      nativeCoeffExterior (actualBookImaginaryConnection α)=
        nativeCoeffPullback π (actualBookImaginaryCurvature β) ∧
      nativeCoeffMap actualBookChernWeight (actualBookImaginaryCurvature β)=
        nativeCoeffMap Complex.ofRealCLM (-β : Form H B 2) := by
  refine ⟨native_coeff_map_smooth _ _ hβs,?_,?_⟩
  · change nativeCoeffExterior (nativeCoeffMap actualBookImaginaryCoefficient α)=
      nativeCoeffPullback π (nativeCoeffMap actualBookImaginaryCoefficient β)
    rw [native_coeff_map_exterior _ _ hs,←native_coeff_map_pullback]
    exact congrArg (nativeCoeffMap actualBookImaginaryCoefficient) hβ.symm
  · change nativeCoeffMap actualBookChernWeight (nativeCoeffMap actualBookImaginaryCoefficient β)=_
    rw [native_coeff_map_comp,actual_book_chern_weight_imaginary_sign]
    funext p
    ext v
    change -Complex.ofRealCLM (β p v)=Complex.ofRealCLM (-(β p v))
    exact (map_neg _ _).symm

theorem actual_native_coeff_real_scale {k : ℕ} (t : ℝ) (A : Form F Z k) :
    (nativeCoeffMap (ContinuousLinearMap.toSpanSingleton ℝ t) A : NativeCoeffForm F Z ℝ k)=t • A := by
  funext p
  ext v
  change A p v * t=t * A p v
  exact mul_comm _ _

theorem actual_book_real_form_exterior_smul {k : ℕ} (t : ℝ) (A : Form F Z k)
    (hA : A.IsSmooth) :
    Form.exteriorDerivative (t • A)=t • Form.exteriorDerivative A := by
  have h := native_coeff_map_exterior (ContinuousLinearMap.toSpanSingleton ℝ t) A hA
  change Form.exteriorDerivative (nativeCoeffMap (ContinuousLinearMap.toSpanSingleton ℝ t) A)=
    nativeCoeffMap (ContinuousLinearMap.toSpanSingleton ℝ t) (Form.exteriorDerivative A) at h
  simpa only [actual_native_coeff_real_scale] using h

section RealMarking

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup IR ∞ G]

/-- If the existing real-coordinate connection was normalized
at coordinate unit 1, its true normalized original period-one
version is obtained by dividing by the measured derivative of
the marking. The same actual division applies to curvature.
The sign of the marking is not silently discarded. -/
theorem actual_marked_circle_connection_curvature_rescale
    (j : ActualBookCircleMarking G) (φ : SmoothAction ℝ G F Z)
    (π : Z→B) (α : Form F Z 1) (β : Form H B 2) (hs : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α) :
    let τ := j.scale⁻¹
    let A : Form F Z 1 := τ • α
    let C : Form H B 2 := τ • β
    A.IsSmooth ∧
      (∀ z, Form.eval₁ A z
        ((show ℝ→L[ℝ] F from mfderiv IR IZ (fun t : ℝ => φ.action (j.exp t) z) 0) 1)=1) ∧
      (Form.pullback π C : Form F Z 2)=Form.exteriorDerivative A := by
  let τ := j.scale⁻¹
  have hSm := native_coeff_map_smooth (ContinuousLinearMap.toSpanSingleton ℝ τ) α hs
  rw [actual_native_coeff_real_scale] at hSm
  refine ⟨hSm,?_,?_⟩
  · intro z
    let X : F := φ.fundamental (1:ℝ) z
    let A : F→L[ℝ] ℝ := nativeOneCovector (show F [⋀^Fin 1]→L[ℝ] ℝ from α z)
    have hA : A X=1 :=
      (nativeOneCovector_eval (show F [⋀^Fin 1]→L[ℝ] ℝ from α z) X).trans (hNorm z)
    change Form.eval₁ (τ • α) z
      ((show ℝ→L[ℝ] F from mfderiv IR IZ (fun t : ℝ => φ.action (j.exp t) z) 0) 1)=1
    rw [actual_book_marked_circle_fundamental_scale j φ z]
    change τ * Form.eval₁ α z (j.scale • X)=1
    have ha : A (j.scale • X)=Form.eval₁ α z (show TangentSpace IZ z from j.scale • X) :=
      nativeOneCovector_eval (show F [⋀^Fin 1]→L[ℝ] ℝ from α z) (j.scale • X)
    calc
      _=τ * A (j.scale • X) := congrArg (fun x : ℝ => τ*x) ha.symm
      _=1 := by
        rw [map_smul,hA,smul_eq_mul,mul_one]
        exact inv_mul_cancel₀ j.scale_ne_zero
  · change (Form.pullback π (τ • β) : Form F Z 2)=Form.exteriorDerivative (τ • α)
    rw [actual_book_real_form_exterior_smul τ α hs,←hβ]
    funext z
    ext u
    rfl

end RealMarking
end Forms

#print axioms actual_book_imaginary_coefficient_apply
#print axioms actual_book_chern_weight_imaginary_sign
#print axioms actual_book_imaginary_coeff_has_zero_real_part
#print axioms actual_book_imaginary_connection_calibrated
#print axioms actual_book_curvature_and_signed_representative
#print axioms actual_native_coeff_real_scale
#print axioms actual_book_real_form_exterior_smul
#print axioms actual_marked_circle_connection_curvature_rescale

end CannasHarness.Smooth.Ch30BookCircle
