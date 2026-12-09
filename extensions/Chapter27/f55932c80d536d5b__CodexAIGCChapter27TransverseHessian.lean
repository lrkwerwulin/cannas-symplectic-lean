import CannasHarness.CodexAIGCChapter27SymmetricDualForms

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27TransverseHessian
open Ch27SymmetricDualForms
variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Any product-coordinate inverse whose horizontal space is identified with the
Hessian kernel gives a nondegenerate form on the vertical space. No assertion
that the vertical image is a preselected complement is needed. -/
theorem vertical_nondegenerate_of_horizontal_kernel
    (B : Form X) (hB : ∀ a b, B a b = B b a)
    (D : (E × V) ≃L[ℝ] X)
    (hK : ∀ z : X, B z = 0 ↔ ∃ b : E, D (b,0) = z)
    (v : V) (hv : ∀ w : V, B (D (0,v)) (D (0,w)) = 0) : v = 0 := by
  have hz : B (D (0,v)) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨⟨b,w⟩, rfl⟩ := D.surjective z
    have hh : B (D (b,0)) = 0 := (hK _).mpr ⟨b,rfl⟩
    have hsum : (b,w) = (b,0) + (0,w) := by simp
    rw [hsum, map_add, map_add, hB (D (0,v)) (D (b,0)), hh, hv w]
    simp
  obtain ⟨b,hb⟩ := (hK (D (0,v))).mp hz
  exact (congrArg Prod.snd (D.injective hb)).symm

end CannasHarness.Smooth.Ch27TransverseHessian
