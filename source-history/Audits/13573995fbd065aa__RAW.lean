import CannasHarness.Chapter13ActualHomework9PsiContractible

set_option autoImplicit false
set_option warningAsError true

open Set Function Module Topology
open CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

theorem rawHomework9_literal_Psi_homeomorphism (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0)
    (R : BookComplements L₀) (hR : ∀ x, x∈R.1 ↔ ∀ y∈R.1, Ω y x=0)
    (b : Basis ι ℝ R.1) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookPositiveMetrics L₀) :=
      bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
    ∃ e : BookCompatibleStructures Ω ≃ₜ (BookGrassmannChart Ω L₀ × BookPositiveMetrics L₀),
      ∀ J, (e J).1.1.1=Submodule.map J.1 L₀ ∧ ∀ a x : L₀, (e J).2.1 a x=Ω a (J.1 x) :=
  ⟨bookActualPsiGrassmannHomeo Ω L₀ h₀ R hR b alt hN,
    bookActualPsiGrassmannHomeo_literal Ω L₀ h₀ R hR b alt hN⟩

theorem rawHomework9_actual_compatible_J_strong_contraction (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) (L₀ : Submodule ℝ V)
    (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0)
    (R : BookComplements L₀) (hR : ∀ x, x∈R.1 ↔ ∀ y∈R.1, Ω y x=0)
    (b : Basis ι ℝ R.1) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleOperatorTopology Ω L₀ h₀ R hR b
    ∃ c : BookCompatibleStructures Ω,
      ∃ H : Set.Icc (0:ℝ) 1 × BookCompatibleStructures Ω → BookCompatibleStructures Ω,
        Continuous H ∧ (∀ J, H (⟨0,le_rfl,zero_le_one⟩,J)=J) ∧
        (∀ J, H (⟨1,zero_le_one,le_rfl⟩,J)=c) ∧ ∀ t, H (t,c)=c :=
  bookCompatibleStructures_strongContraction_viaPsi Ω L₀ h₀ R hR b alt hN

#print axioms rawHomework9_literal_Psi_homeomorphism
#print axioms rawHomework9_actual_compatible_J_strong_contraction
