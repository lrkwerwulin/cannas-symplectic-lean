import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCUnnumbered25CircleGaugePairing
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! §26.4, physical p.175 b012: the literal first-factor circle
translation on the actual two-torus, with the global angle area form. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26TorusTranslation

abbrev CircleModel := EuclideanSpace ℝ (Fin 1)
abbrev Torus := Circle × Circle
abbrev TorusModel := CircleModel × CircleModel

local instance : ChartedSpace TorusModel Torus :=
  prodChartedSpace CircleModel Circle CircleModel Circle

local instance : IsManifold 𝓘(ℝ,TorusModel) ∞ Torus := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact IsManifold.prod Circle Circle

/-- First-factor rotation by the actual circle group. -/
def firstRotation : SmoothAction CircleModel Circle TorusModel Torus where
  action := fun g p => (g * p.1, p.2)
  one := by intro p; simp
  mul := by intro g h p; simp [mul_assoc]
  smooth := by
    simp only [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
    exact (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- The actual global angular one-form on the unit circle:
η_z(V) = Im(conj(z) · dι_z(V)) for its inclusion into ℂ. -/
def angleForm : Form CircleModel Circle 1 := fun z =>
  let ambient : CircleModel →L[ℝ] ℂ := mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) (fun q : Circle => (q : ℂ)) z
  let η : CircleModel →L[ℝ] ℝ :=
    Complex.imCLM.comp (((star (z : ℂ)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ |>.comp ambient)
  ContinuousAlternatingMap.ofSubsingleton ℝ CircleModel ℝ (0 : Fin 1) η

/-- The literal globally defined dθ₁ ∧ dθ₂. -/
def angleArea : Form TorusModel Torus 2 :=
  ch25WedgeOne (Form.pullback (E := TorusModel) Prod.fst angleForm)
    (Form.pullback (E := TorusModel) Prod.snd angleForm)

/-- The actual transverse closed curve, rotating the second factor. -/
def transverseCurve (t : ℝ) : Torus := (1, Circle.exp t)

theorem transverseCurve_smooth :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusModel) ∞ transverseCurve := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact contMDiff_const.prodMk contMDiff_circleExp

theorem transverseCurve_closed : transverseCurve (2 * Real.pi) = transverseCurve 0 := by
  have he : Circle.exp (2 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one]
    push_cast
    simpa [mul_assoc] using Complex.exp_two_pi_mul_I
  simp [transverseCurve, he, Circle.exp_zero]

/-- The literal original counterexample, with the claimed form tied to the
actual angular area tensor, not a free supplied symplectic form.
This is a typed source proposition, not yet a proof of that proposition. -/
def firstRotation_symplectic_notHamiltonianStatement : Prop :=
  ∃ w : SymplecticForm TorusModel Torus, w.form = angleArea ∧
    firstRotation.IsSymplectic w ∧ ¬ firstRotation.IsHamiltonian w

end CannasHarness.Smooth.Ch26TorusTranslation

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.firstRotation
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleArea
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.transverseCurve_closed
#print axioms CannasHarness.Smooth.Ch26TorusTranslation.firstRotation_symplectic_notHamiltonianStatement
