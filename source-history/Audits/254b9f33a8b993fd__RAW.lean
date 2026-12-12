import CannasHarness.Chapter14ActualHW10IndependentHolomorphic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true

open Filter Module
open scoped ContDiff Topology
open CannasHarness.Smooth.HW10Actual

abbrev HW10RealSpace (n : ℕ) := EuclideanSpace ℝ (Fin (2*n))

theorem rawHomework10_2a_actual_native_derivative_kills_Nijenhuis
    (n : ℕ) (J : FlatAlmostComplex (HW10RealSpace n))
    (f : HW10RealSpace n→ℂ) (p : HW10RealSpace n)
    (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x v : HW10RealSpace n, fderiv ℝ f x (J.endomorphism x v)=Complex.I*fderiv ℝ f x v)
    (V W : HW10RealSpace n→HW10RealSpace n)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    fderiv ℝ f p
      (modelNativeBracket (jField J V) (jField J W) p -
        J.endomorphism p (modelNativeBracket V (jField J W) p) -
        J.endomorphism p (modelNativeBracket (jField J V) W p) -
        modelNativeBracket V W p)=0 := by
  rw [←flatNijenhuis_actual_manifold_bracket]
  exact flatNijenhuis_derivative_zero J (hf.contDiffAt.of_le (by decide)) (Eventually.of_forall hh)
    (hV.contDiffAt.differentiableAt (by simp)) (hW.contDiffAt.differentiableAt (by simp))

theorem rawHomework10_2b_actual_independent_n_holomorphic_functions
    (n : ℕ) (J : FlatAlmostComplex (HW10RealSpace n)) (f : Fin n→HW10RealSpace n→ℂ)
    (p : HW10RealSpace n)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hh : ∀ i (x v : HW10RealSpace n),
      fderiv ℝ (f i) x (J.endomorphism x v)=Complex.I*fderiv ℝ (f i) x v)
    (b : Basis (Fin n ⊕ Fin n) ℝ (Module.Dual ℝ (HW10RealSpace n)))
    (hre : ∀ i, b (Sum.inl i)=realPartDifferential (f i) p)
    (him : ∀ i, b (Sum.inr i)=imaginaryPartDifferential (f i) p)
    (V W : HW10RealSpace n→HW10RealSpace n)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    flatNijenhuis J V W p=0 :=
  flatNijenhuis_zero_of_independent_holomorphic J f (fun i => (hf i).contDiffAt.of_le (by decide))
    (fun i => Eventually.of_forall (hh i)) b hre him
    (hV.contDiffAt.differentiableAt (by simp)) (hW.contDiffAt.differentiableAt (by simp))

#print axioms rawHomework10_2a_actual_native_derivative_kills_Nijenhuis
#print axioms rawHomework10_2b_actual_independent_n_holomorphic_functions
