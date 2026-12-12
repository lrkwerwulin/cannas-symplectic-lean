import CannasHarness.Chapter13ActualHomework9ReferenceExistence
import CannasHarness.Chapter13ActualHomework9PsiContractible

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w z
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable {κ : Type z} [Fintype κ] [DecidableEq κ]

theorem bookOperatorChangeBasis_matrix (b : Basis ι ℝ V) (d : Basis κ ℝ V)
    (J : Module.End ℝ V) :
    LinearMap.toMatrix d d J =
      LinearMap.toMatrix b d (LinearMap.id : Module.End ℝ V) *
        (LinearMap.toMatrix b b J * LinearMap.toMatrix d b (LinearMap.id : Module.End ℝ V)) := by
  rw [←LinearMap.toMatrix_comp d b b,←LinearMap.toMatrix_comp d b d,
    LinearMap.comp_id,LinearMap.id_comp]

abbrev bookCompatibleInBasisTopology (Ω : LinearMap.BilinForm ℝ V)
    (b : Basis ι ℝ V) : TopologicalSpace (BookCompatibleStructures Ω) :=
  TopologicalSpace.induced (fun J : BookCompatibleStructures Ω => LinearMap.toMatrix b b J.1)
    inferInstance

theorem bookContinuous_changeOperatorBasis (Ω : LinearMap.BilinForm ℝ V)
    (b : Basis ι ℝ V) (d : Basis κ ℝ V) :
    @Continuous (BookCompatibleStructures Ω) (Matrix κ κ ℝ)
      (bookCompatibleInBasisTopology Ω b) inferInstance
      (fun J => LinearMap.toMatrix d d J.1) := by
  letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleInBasisTopology Ω b
  have hb : Continuous (fun J : BookCompatibleStructures Ω => LinearMap.toMatrix b b J.1) :=
    continuous_induced_dom
  have h₁ : Continuous (fun _ : BookCompatibleStructures Ω =>
      LinearMap.toMatrix b d (LinearMap.id : Module.End ℝ V)) := continuous_const
  have h₂ : Continuous (fun _ : BookCompatibleStructures Ω =>
      LinearMap.toMatrix d b (LinearMap.id : Module.End ℝ V)) := continuous_const
  exact (h₁.matrix_mul (hb.matrix_mul h₂)).congr
    (fun J => (bookOperatorChangeBasis_matrix b d J.1).symm)

theorem bookCompatibleInBasisTopology_eq (Ω : LinearMap.BilinForm ℝ V)
    (b : Basis ι ℝ V) (d : Basis κ ℝ V) :
    bookCompatibleInBasisTopology Ω b=bookCompatibleInBasisTopology Ω d := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp (bookContinuous_changeOperatorBasis Ω b d)
  · exact continuous_iff_le_induced.mp (bookContinuous_changeOperatorBasis Ω d b)

variable [FiniteDimensional ℝ V]

theorem bookCanonicalPsiHomeo_exists_forAnyBasis (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) (L₀ : Submodule ℝ V)
    (h₀ : BookLagrangian Ω L₀) (d : Basis κ ℝ V) :
    ∃ (R : BookComplements L₀) (hR : BookLagrangian Ω R.1)
      (b : Basis (Fin (finrank ℝ R.1)) ℝ R.1),
      letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleInBasisTopology Ω d
      letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
      letI : TopologicalSpace (BookPositiveMetrics L₀) :=
        bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
      ∃ F : BookCompatibleStructures Ω ≃ₜ (BookGrassmannChart Ω L₀×BookPositiveMetrics L₀),
        ∀ J, (F J).1.1.1=Submodule.map J.1 L₀ ∧
          ∀ a x : L₀, (F J).2.1 a x=Ω a (J.1 x) := by
  obtain ⟨R,hR⟩ := bookActualReferenceLagrangian_exists Ω alt hN L₀ h₀
  let b := Module.finBasis ℝ R.1
  refine ⟨R,hR,b,?_⟩
  let Property : TopologicalSpace (BookCompatibleStructures Ω) → Prop := fun t =>
    letI : TopologicalSpace (BookCompatibleStructures Ω) := t
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    letI : TopologicalSpace (BookPositiveMetrics L₀) :=
      bookMetricMatrixTopology (bookDualLagrangianBasis Ω L₀ h₀ R hR b)
    ∃ F : BookCompatibleStructures Ω ≃ₜ (BookGrassmannChart Ω L₀×BookPositiveMetrics L₀),
      ∀ J, (F J).1.1.1=Submodule.map J.1 L₀ ∧
        ∀ a x : L₀, (F J).2.1 a x=Ω a (J.1 x)
  change Property (bookCompatibleInBasisTopology Ω d)
  have ht : bookCompatibleOperatorTopology Ω L₀ h₀ R hR b=bookCompatibleInBasisTopology Ω d :=
    bookCompatibleInBasisTopology_eq Ω (bookFixedSymplecticOperatorBasis Ω L₀ h₀ R hR b) d
  have hh : Property (bookCompatibleOperatorTopology Ω L₀ h₀ R hR b) :=
    ⟨bookActualPsiGrassmannHomeo Ω L₀ h₀ R hR b alt hN,
      bookActualPsiGrassmannHomeo_literal Ω L₀ h₀ R hR b alt hN⟩
  exact ht ▸ hh

/-- The stated final consequence of Homework 9, with no complementary
Lagrangian, compatible structure or specially chosen ambient basis assumed. -/
theorem bookCompatibleStructures_contractible_viaPsi_in_any_basis
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀) (d : Basis κ ℝ V) :
    letI : TopologicalSpace (BookCompatibleStructures Ω) := bookCompatibleInBasisTopology Ω d
    ∃ c : BookCompatibleStructures Ω,
      ∃ H : BookInterval×BookCompatibleStructures Ω→BookCompatibleStructures Ω,
        Continuous H ∧ (∀ J, H (bookZeroTime,J)=J) ∧
        (∀ J, H (bookOneTime,J)=c) ∧ ∀ t, H (t,c)=c := by
  obtain ⟨R,hR⟩ := bookActualReferenceLagrangian_exists Ω alt hN L₀ h₀
  let b := Module.finBasis ℝ R.1
  let Property : TopologicalSpace (BookCompatibleStructures Ω)→Prop := fun t =>
    letI : TopologicalSpace (BookCompatibleStructures Ω) := t
    ∃ c : BookCompatibleStructures Ω,
      ∃ H : BookInterval×BookCompatibleStructures Ω→BookCompatibleStructures Ω,
        Continuous H ∧ (∀ J, H (bookZeroTime,J)=J) ∧
        (∀ J, H (bookOneTime,J)=c) ∧ ∀ t, H (t,c)=c
  change Property (bookCompatibleInBasisTopology Ω d)
  have ht : bookCompatibleOperatorTopology Ω L₀ h₀ R hR b=bookCompatibleInBasisTopology Ω d :=
    bookCompatibleInBasisTopology_eq Ω (bookFixedSymplecticOperatorBasis Ω L₀ h₀ R hR b) d
  have hh : Property (bookCompatibleOperatorTopology Ω L₀ h₀ R hR b) :=
    bookCompatibleStructures_strongContraction_viaPsi Ω L₀ h₀ R hR b alt hN
  exact ht ▸ hh

#print axioms bookCompatibleInBasisTopology_eq
#print axioms bookCanonicalPsiHomeo_exists_forAnyBasis
#print axioms bookCompatibleStructures_contractible_viaPsi_in_any_basis
end CannasHarness.Smooth.HW09ActualPsi
