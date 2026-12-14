import CannasHarness.Chapter20ActualLocalHamiltonian

/- Literal open-product Legendre and Hamiltonian formulas; no hypotheses off U. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualLocalHamiltonian

open CannasHarness.Chapter20ActualLocalHamiltonian

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem raw_original_open_legendre_hamiltonian
    (U : Set X) (hU : IsOpen U) (F : X × V → ℝ)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set V)))
    (hb : ∀ x ∈ U, Function.Bijective (fun v : V => fderiv ℝ (fun w : V => F (x,w)) v))
    (hB : ∀ z : X × V, z.1 ∈ U → ∃ B : V ≃L[ℝ] (V →L[ℝ] ℝ),
      fderiv ℝ (fun v : V => fderiv ℝ (fun w : V => F (z.1,w)) v) z.2 =
        B.toContinuousLinearMap) :
    ∃ e : OpenPartialHomeomorph (X × V) (X × (V →L[ℝ] ℝ)),
      e.source = U ×ˢ univ ∧ e.target = U ×ˢ univ ∧
      (∀ x ∈ U, ∀ v : V, e (x,v) = (x, fderiv ℝ (fun w : V => F (x,w)) v)) ∧
      ContDiffOn ℝ ∞ (fun p : X × (V →L[ℝ] ℝ) => p.2 (e.symm p).2 - F (e.symm p))
        (U ×ˢ univ) := by
  refine ⟨legendrePartial U F hU hf hb hB, rfl, rfl, ?_, hamiltonianOn_smooth U F hU hf hb hB⟩
  intro x hx v
  rfl

#print axioms raw_original_open_legendre_hamiltonian

end CannasHarness.RAW.Chapter20ActualLocalHamiltonian
