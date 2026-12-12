import CannasHarness.Chapter13ActualHomework9Unconditional

set_option autoImplicit false
set_option warningAsError true

open Set Function Module Topology
open CannasHarness.Smooth.HW09ActualPsi

universe u z
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {κ : Type z} [Fintype κ] [DecidableEq κ]

/-- Literal original Ψ with a genuinely constructed polarizing chart; none
of the compatible-structure, transverse-complement or homeomorphism data is an assumption. -/
theorem rawHomework9_unconditional_actual_Psi (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) (L₀ : Submodule ℝ V)
    (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0) (d : Basis κ ℝ V) :
    ∃ (R : BookComplements L₀) (hR : ∀ x, x∈R.1 ↔ ∀ y∈R.1, Ω y x=0)
      (b : Basis (Fin (finrank ℝ R.1)) ℝ R.1),
      letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleInBasisTopology Ω d
      letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
      letI : TopologicalSpace (BookPositiveMetrics L₀) :=
        bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
      ∃ F : BookCompatibleStructures Ω ≃ₜ (BookGrassmannChart Ω L₀×BookPositiveMetrics L₀),
        ∀ J, (F J).1.1.1=Submodule.map J.1 L₀ ∧
          ∀ a x : L₀, (F J).2.1 a x=Ω a (J.1 x) :=
  bookCanonicalPsiHomeo_exists_forAnyBasis Ω alt hN L₀ h₀ d

/-- Actual strong contraction of the compatible structures in the standard
endomorphism matrix topology of any ambient basis. -/
theorem rawHomework9_unconditional_actual_compatible_J_strong_contraction
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0) (d : Basis κ ℝ V) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleInBasisTopology Ω d
    ∃ c : BookCompatibleStructures Ω,
      ∃ H : Set.Icc (0:ℝ) 1 × BookCompatibleStructures Ω → BookCompatibleStructures Ω,
        Continuous H ∧ (∀ J, H (⟨0,le_rfl,zero_le_one⟩,J)=J) ∧
        (∀ J, H (⟨1,zero_le_one,le_rfl⟩,J)=c) ∧ ∀ t, H (t,c)=c :=
  bookCompatibleStructures_contractible_viaPsi_in_any_basis Ω alt hN L₀ h₀ d

#print axioms rawHomework9_unconditional_actual_Psi
#print axioms rawHomework9_unconditional_actual_compatible_J_strong_contraction
