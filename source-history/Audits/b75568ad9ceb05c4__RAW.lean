import CannasHarness.HW23ActualTrivialDiagonalBorel

set_option autoImplicit false
set_option warningAsError true
open Set
namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualTrivialBorel

theorem literal_actual_radian_trivial_borel_contraction {B E : Type*}
    [TopologicalSpace B] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    (e₀ : E) (C : Set.Icc (0 : ℝ) 1 × E → E) (hC : Continuous C)
    (h₀ : ∀ e : E, C (⟨0,by simp⟩,e) = e)
    (h₁ : ∀ e : E, C (⟨1,by simp⟩,e) = e₀) :
    let G := AddCircle (2 * Real.pi)
    let r := trivialBorelRel G B E
    let Q := Quotient r
    let π := actualTrivialBorelProjection G B E
    (∀ a b : B × G × E, r a b ↔ ∃ g : G, (b.1,g + b.2.1,g +ᵥ b.2.2) = a) ∧
    (∀ (b : B) (g : G) (e : E), π (Quotient.mk r (b,g,e)) = b) ∧
    ∃ H : Q ≃ₜ B × E,
      (∀ (b : B) (g : G) (e : E), H (Quotient.mk r (b,g,e)) = (b,-g +ᵥ e)) ∧
      (∀ (b : B) (e : E), H.symm (b,e) = Quotient.mk r (b,0,e)) ∧
      ∃ (s : B → Q) (K : Set.Icc (0 : ℝ) 1 × Q → Q),
        Continuous s ∧ Continuous K ∧
        (∀ b, s b = Quotient.mk r (b,0,e₀)) ∧ (∀ b, π (s b) = b) ∧
        (∀ q, K (⟨0,by simp⟩,q) = q) ∧ (∀ q, K (⟨1,by simp⟩,q) = s (π q)) ∧
        (∀ t q, π (K (t,q)) = π q) ∧
        ((∀ t, C (t,e₀) = e₀) → ∀ t b, K (t,s b) = s b) := by
  let G := AddCircle (2 * Real.pi)
  exact ⟨fun _ _ => Iff.rfl,actualTrivialBorelProjection_mk G B E,actualTrivialBorelHomeo G B E,
    actualTrivialBorelHomeo_mk G B E,actualTrivialBorelHomeo_symm_pair G B E,
    actualTrivialBorel_fiberwise_contraction G B E e₀ C hC h₀ h₁⟩

#print axioms literal_actual_radian_trivial_borel_contraction
end CannasHarness.Raw
