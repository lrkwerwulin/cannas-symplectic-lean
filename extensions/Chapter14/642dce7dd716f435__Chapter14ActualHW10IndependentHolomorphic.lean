import CannasHarness.Chapter14ActualHW10HolomorphicAnnihilation
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open scoped ContDiff
open Module
namespace CannasHarness.Smooth.HW10Actual

universe u w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type w}

def realPartDifferential (f : E→ℂ) (p : E) : Module.Dual ℝ E :=
  (Complex.reCLM.comp (fderiv ℝ f p)).toLinearMap

def imaginaryPartDifferential (f : E→ℂ) (p : E) : Module.Dual ℝ E :=
  (Complex.imCLM.comp (fderiv ℝ f p)).toLinearMap

/-- Homework 10.2(b): the actual real/imaginary differential covectors span
via a literal model dual basis; there is no assumed Nijenhuis implication. -/
theorem flatNijenhuis_zero_of_independent_holomorphic
    (J : FlatAlmostComplex E) {p : E} (f : ι→E→ℂ)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (hh : ∀ i, HolomorphicNear J (f i) p)
    (b : Basis (ι⊕ι) ℝ (Module.Dual ℝ E))
    (hre : ∀ i, b (Sum.inl i)=realPartDifferential (f i) p)
    (him : ∀ i, b (Sum.inr i)=imaginaryPartDifferential (f i) p)
    {V W : E→E} (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p) :
    flatNijenhuis J V W p=0 := by
  let N := flatNijenhuis J V W p
  have hz (i : ι) : fderiv ℝ (f i) p N=0 :=
    flatNijenhuis_derivative_zero J (hf i) (hh i) hV hW
  apply Module.eval_apply_injective ℝ
  rw [map_zero]
  apply b.ext
  rintro (i | i)
  · change b (Sum.inl i) N=0
    rw [hre]
    change (fderiv ℝ (f i) p N).re=0
    simp only [hz,Complex.zero_re]
  · change b (Sum.inr i) N=0
    rw [him]
    change (fderiv ℝ (f i) p N).im=0
    simp only [hz,Complex.zero_im]

#print axioms flatNijenhuis_zero_of_independent_holomorphic
end CannasHarness.Smooth.HW10Actual
