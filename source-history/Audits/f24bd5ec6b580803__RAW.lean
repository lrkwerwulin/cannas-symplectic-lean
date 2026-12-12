import CannasHarness.Chapter13ActualHomework9PsiBijection
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Module CannasHarness.Smooth.HW09ActualPsi
namespace RawCannasHomework9Psi
universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def LiteralBookCompatible (Ω : LinearMap.BilinForm ℝ V) :=
  {J : V→ₗ[ℝ]V // (∀ x : V, J (J x)= -x) ∧
    (∀ x y : V, Ω x (J y)=Ω y (J x)) ∧ (∀ x : V, x≠0 → 0<Ω x (J x))}

def literalBookCompatibleEquiv (Ω : LinearMap.BilinForm ℝ V) :
    LiteralBookCompatible Ω ≃ BookCompatibleStructures Ω where
  toFun J := ⟨J.1,LinearMap.ext J.2.1,J.2.2⟩
  invFun J := ⟨J.1,bookCompatible_sq J,J.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_homework9_1_2_exact_Psi (Ω : LinearMap.BilinForm ℝ V)
    (hAlt : ∀ x : V, Ω x x=0) (L₀ : Submodule ℝ V)
    (hL₀ : ∀ x : V, x∈L₀ ↔ ∀ u∈L₀, Ω u x=0) :
    ∃ Ψ : LiteralBookCompatible Ω ≃
      ({L : Submodule ℝ V // (∀ x : V, x∈L ↔ ∀ u∈L, Ω u x=0) ∧ IsCompl L₀ L} ×
        {G : LinearMap.BilinForm ℝ L₀ // (∀ x y : L₀, G x y=G y x) ∧
          (∀ x : L₀, x≠0 → 0<G x x)}),
      (∀ J, (Ψ J).1.1=Submodule.map J.1 L₀) ∧
      (∀ J (x y : L₀), (Ψ J).2.1 x y=Ω x (J.1 y)) := by
  refine ⟨(literalBookCompatibleEquiv Ω).trans (bookHomework9PsiEquiv Ω hAlt L₀ hL₀),?_,?_⟩
  · intro J
    rfl
  · intro J x y
    rfl

#print axioms raw_homework9_1_2_exact_Psi
end RawCannasHomework9Psi
