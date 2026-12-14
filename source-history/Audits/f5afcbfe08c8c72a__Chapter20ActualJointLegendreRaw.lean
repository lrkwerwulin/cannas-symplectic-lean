import CannasHarness.Chapter20ActualJointLegendre

/- Literal p.123 exercise audit in the actual full coordinate product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CannasHarness.Chapter20ActualJointLegendre.Raw

open CannasHarness.Chapter20ActualJointLegendre

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem raw_original_legendre_and_hamiltonian
    (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : X, Function.Bijective (fun v : V => fderiv ℝ (fun w : V => F (x,w)) v))
    (hB : ∀ z : X × V, ∃ B : V ≃L[ℝ] (V →L[ℝ] ℝ),
      fderiv ℝ (fun v : V => fderiv ℝ (fun w : V => F (z.1,w)) v) z.2 =
        B.toContinuousLinearMap) :
    ∃ e : (X × V) ≃ (X × (V →L[ℝ] ℝ)),
      (∀ z : X × V, e z = (z.1, fderiv ℝ (fun w : V => F (z.1,w)) z.2)) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ContDiff ℝ ∞ (fun z : X × (V →L[ℝ] ℝ) =>
        z.2 (e.symm z).2 - F (e.symm z)) := by
  refine ⟨legendreEquiv F hb, fun z => rfl, legendre_smooth F hf,
    legendre_inverse_smooth F hf hb hB, hamiltonian_smooth F hf hb hB⟩

#print axioms raw_original_legendre_and_hamiltonian

end CannasHarness.Chapter20ActualJointLegendre.Raw
