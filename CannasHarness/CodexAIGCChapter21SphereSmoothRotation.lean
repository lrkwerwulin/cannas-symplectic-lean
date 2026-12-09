import CannasHarness.CodexAIGCChapter21SphereRotation
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # The actual sphere rotation is a smooth circle action
Cannas da Silva §21.4, PDF 137:b009, smooth action component.
No preservation of the area form or Hamiltonian generator is asserted. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff
open Metric

namespace CannasHarness.Smooth.Ch21SphereRotation

open Ch18Pendulum

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

private def ambientRotation (p : ℂ × Ambient) : Ambient :=
  WithLp.toLp 2 ![p.1.re * p.2 0 - p.1.im * p.2 1,
    p.1.im * p.2 0 + p.1.re * p.2 1, p.2 2]

private theorem ambientRotation_contDiff : ContDiff ℝ ∞ ambientRotation := by
  have hre : ContDiff ℝ ∞ (fun p : ℂ × Ambient ↦ p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun p : ℂ × Ambient ↦ p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun p : ℂ × Ambient ↦ p.2 i) :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (hre.mul (hx 0)).sub (him.mul (hx 1))
  · exact (him.mul (hx 0)).add (hre.mul (hx 1))
  · exact hx 2

/-- Joint smoothness on the actual stereographic manifolds, including both poles. -/
theorem rotate_contMDiff : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞
    (fun p : Circle × Sphere ↦ rotate p.1 p.2) := by
  apply ContMDiff.codRestrict_sphere
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun g : Circle ↦ (g : ℂ)) :=
    contMDiff_coe_sphere
  have hx : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ (fun x : Sphere ↦ x.val) :=
    contMDiff_coe_sphere
  have hA : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Ambient)) 𝓘(ℝ, Ambient) ∞ ambientRotation := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ambientRotation_contDiff.contMDiff
  exact hA.comp (hg.prodMap hx)

attribute [local instance] circleAction

/-- Mathlib smooth action structure for the previously verified genuine action. -/
theorem circleAction_contMDiffSMul : ContMDiffSMul (𝓡 1) (𝓡 2) ∞ Circle Sphere :=
  ⟨rotate_contMDiff⟩

#print axioms ambientRotation_contDiff
#print axioms rotate_contMDiff
#print axioms circleAction_contMDiffSMul

end CannasHarness.Smooth.Ch21SphereRotation
