import CannasHarness.CodexAIGCChapter20StabilityDiffeomorphism

/-! # Openness and convexity of the stability set
Cannas da Silva §20.2, Proposition 20.5, PDF 130:b002 (printed p. 122). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Topology
open Set Filter

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The actual stability set is convex. The nonnegative weights may be
zero: both shifts are eventually above the same prescribed threshold. -/
theorem stabilitySet_convex (F : V → ℝ) (hF : HessianPositive F) :
    Convex ℝ (stabilitySet F) := by
  intro ell₁ h₁ ell₂ h₂ a b ha hb hab
  have h₁' : IsStable (linearPerturbation F ell₁) := h₁
  have h₂' : IsStable (linearPerturbation F ell₂) := h₂
  change IsStable (linearPerturbation F (a • ell₁ + b • ell₂))
  refine ⟨(hessianPositive_linearPerturbation_iff F _).2 hF, ?_⟩
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [(tendsto_atTop.mp h₁'.2) c, (tendsto_atTop.mp h₂'.2) c] with x hx₁ hx₂
  have he : linearPerturbation F (a • ell₁ + b • ell₂) x =
      a * linearPerturbation F ell₁ x + b * linearPerturbation F ell₂ x := by
    simp only [linearPerturbation, add_apply,
      smul_apply, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ ↦ t * F x) hab]
  rw [he]
  calc
    c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
      (mul_le_mul_of_nonneg_left hx₂ hb)

/-- The full previously typed Proposition 20.5. -/
theorem stabilitySetOpenConvex (F : V → ℝ) : stabilitySetOpenConvexStatement F := by
  intro hF
  exact ⟨stabilitySet_isOpen F hF, stabilitySet_convex F hF⟩

#print axioms stabilitySet_convex
#print axioms stabilitySetOpenConvex
end CannasHarness.Legendre.Ch20
