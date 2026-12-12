import CannasHarness.Chapter13ActualHomework9SymmetricMatrix

set_option autoImplicit false
set_option warningAsError true

open Module
open CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- Literal, submodule-and-matrix statement. No assumed compatible J is input.
Every coordinate comes from the actual graph and actual Ω-pairing. -/
theorem rawHomework9_actual_symmetric_matrix_scheme (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (nondeg : Ω.Nondegenerate) (L₀ R : Submodule ℝ V)
    (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0)
    (hR : ∀ x, x∈R ↔ ∀ y∈R, Ω y x=0) (trans : IsCompl L₀ R)
    (b : Basis ι ℝ R) :
    ∃ Ξ : {L : Submodule ℝ V //
        (∀ x, x∈L ↔ ∀ y∈L, Ω y x=0) ∧ IsCompl L₀ L} ≃
        {A : Matrix ι ι ℝ // ∀ i j, A i j=A j i},
      ∀ L, ∃ S : R→ₗ[ℝ]L₀,
        (∀ v : V, v∈L.1 ↔ ∃ r : R, (S r : V)+(r : V)=v) ∧
        ∀ i j, (Ξ L).1 i j=Ω (S (b j)) (b i) := by
  let C : BookComplements L₀ := ⟨R,trans⟩
  exact ⟨bookLagrangianGraphMatrixEquiv Ω alt nondeg L₀ h₀ C hR b,
    bookLagrangianGraphMatrixEquiv_actual_graph Ω alt nondeg L₀ h₀ C hR b⟩

theorem rawHomework9_actual_graph_dimension (Ω : LinearMap.BilinForm ℝ V)
    (L₀ R : Submodule ℝ V)
    (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0)
    (hR : ∀ x, x∈R ↔ ∀ y∈R, Ω y x=0) (trans : IsCompl L₀ R) :
    finrank ℝ R=finrank ℝ L₀ :=
  bookReferenceComplement_finrank Ω L₀ h₀ ⟨R,trans⟩ hR

#print axioms rawHomework9_actual_symmetric_matrix_scheme
#print axioms rawHomework9_actual_graph_dimension
