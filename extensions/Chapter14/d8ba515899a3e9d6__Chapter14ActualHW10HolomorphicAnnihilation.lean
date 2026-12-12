import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open scoped ContDiff Manifold Topology
open Filter VectorField
namespace CannasHarness.Smooth.HW10Actual

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual flat almost complex field, not a formal bracket algebra. -/
structure FlatAlmostComplex (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  endomorphism : E → E →L[ℝ] E
  smooth : ContDiff ℝ ∞ endomorphism
  square_neg : ∀ x v, endomorphism x (endomorphism x v) = -v

def jField (J : FlatAlmostComplex E) (V : E→E) : E→E :=
  fun x => J.endomorphism x (V x)

/-- Literal signs of the book's Nijenhuis expression on the native flat model. -/
def flatNijenhuis (J : FlatAlmostComplex E) (V W : E→E) (x : E) : E :=
  lieBracket ℝ (jField J V) (jField J W) x -
    J.endomorphism x (lieBracket ℝ V (jField J W) x) -
    J.endomorphism x (lieBracket ℝ (jField J V) W x) -
    lieBracket ℝ V W x

theorem model_mlieBracket_actual (V W : E→E) (p : E) :
    mlieBracket 𝓘(ℝ,E) V W p=lieBracket ℝ V W p := by
  rw [←mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin,lieBracketWithin_univ]

def modelNativeBracket (V W : E→E) (p : E) : E := mlieBracket 𝓘(ℝ,E) V W p

theorem flatNijenhuis_actual_manifold_bracket (J : FlatAlmostComplex E) (V W : E→E) (p : E) :
    flatNijenhuis J V W p =
      modelNativeBracket (jField J V) (jField J W) p -
        J.endomorphism p (modelNativeBracket V (jField J W) p) -
        J.endomorphism p (modelNativeBracket (jField J V) W p) -
        modelNativeBracket V W p := by
  simp only [modelNativeBracket,model_mlieBracket_actual,flatNijenhuis]

def directional (f : E→ℂ) (V : E→E) : E→ℂ :=
  fun x => fderiv ℝ f x (V x)

def HolomorphicNear (J : FlatAlmostComplex E) (f : E→ℂ) (p : E) : Prop :=
  ∀ᶠ x in 𝓝 p, ∀ v : E,
    fderiv ℝ f x (J.endomorphism x v)=Complex.I * fderiv ℝ f x v

theorem jField_differentiableAt (J : FlatAlmostComplex E) (V : E→E) {p : E}
    (hV : DifferentiableAt ℝ V p) : DifferentiableAt ℝ (jField J V) p :=
  (J.smooth.contDiffAt.differentiableAt (by simp)).clm_apply hV

theorem directional_jField_fderiv (J : FlatAlmostComplex E) {f : E→ℂ} {p : E} {V : E→E}
    (hf : ContDiffAt ℝ 2 f p) (hh : HolomorphicNear J f p) (hV : DifferentiableAt ℝ V p) :
    fderiv ℝ (directional f (jField J V)) p=Complex.I • fderiv ℝ (directional f V) p := by
  have he : directional f (jField J V) =ᶠ[𝓝 p] (fun x => Complex.I • directional f V x) := by
    filter_upwards [hh] with x hx
    exact hx (V x)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hq : DifferentiableAt ℝ (directional f V) p := hD.clm_apply hV
  exact he.fderiv_eq.trans (fderiv_fun_const_smul hq Complex.I)

/-- Homework 10.2(a): actual real derivative of every local J-holomorphic
function annihilates the actual Nijenhuis expression. -/
theorem flatNijenhuis_derivative_zero (J : FlatAlmostComplex E) {f : E→ℂ} {p : E} {V W : E→E}
    (hf : ContDiffAt ℝ 2 f p) (hh : HolomorphicNear J f p)
    (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p) :
    fderiv ℝ f p (flatNijenhuis J V W p)=0 := by
  have hJV := jField_differentiableAt J V hV
  have hJW := jField_differentiableAt J W hW
  have hx : ∀ v : E, fderiv ℝ f p (J.endomorphism p v)=Complex.I*fderiv ℝ f p v :=
    hh.self_of_nhds
  have hbr (X Y : E→E) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
      fderiv ℝ f p (lieBracket ℝ X Y p) =
        fderiv ℝ (directional f Y) p (X p)-fderiv ℝ (directional f X) p (Y p) :=
    VectorField.fderiv_apply_lieBracket hf (by simp) hY hX
  simp only [flatNijenhuis,map_sub,hx]
  rw [hbr (jField J V) (jField J W) hJV hJW,hbr V (jField J W) hV hJW,
    hbr (jField J V) W hJV hW,hbr V W hV hW,
    directional_jField_fderiv J hf hh hV,directional_jField_fderiv J hf hh hW]
  simp only [smul_apply,smul_eq_mul]
  calc
    _ = (Complex.I*Complex.I+1) *
        (fderiv ℝ (directional f V) p (W p)-fderiv ℝ (directional f W) p (V p)) := by ring
    _ = 0 := by rw [Complex.I_mul_I,neg_add_cancel,zero_mul]

#print axioms model_mlieBracket_actual
#print axioms flatNijenhuis_actual_manifold_bracket
#print axioms flatNijenhuis_derivative_zero
end CannasHarness.Smooth.HW10Actual
