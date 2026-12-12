import CannasHarness.Chapter13ActualHomework9GraphContraction
import CannasHarness.Chapter13ActualHomework9FullFrameQuotient

set_option autoImplicit false
set_option warningAsError true

open Set Function Module Topology
open CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

theorem rawHomework9_transverse_contraction_in_open_grassmann_chart (Ω : LinearMap.BilinForm ℝ V)
    (hAlt : Ω.IsAlt) (hN : Ω.Nondegenerate) (L₀ : Submodule ℝ V)
    (R : BookComplements L₀) (h₀ : ∀ x, x∈L₀ ↔ ∀ y∈L₀, Ω y x=0)
    (hR : ∀ x, x∈R.1 ↔ ∀ y∈R.1, Ω y x=0) (b : Basis ι ℝ R.1) :
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    IsOpen ({L | IsCompl L₀ L.1} : Set (BookGrassmannLagrangians Ω)) ∧
    ∃ c : BookGrassmannChart Ω L₀, ∃ H :
        Set.Icc (0 : ℝ) 1 × BookGrassmannChart Ω L₀ → BookGrassmannChart Ω L₀,
      Continuous H ∧ (∀ L, H (⟨0,le_rfl,zero_le_one⟩,L)=L) ∧
      (∀ L, H (⟨1,zero_le_one,le_rfl⟩,L)=c) ∧ ∀ t, H (t,c)=c :=
  ⟨bookGrassmannChart_isOpen Ω L₀ h₀ R hR b,
    bookActualGrassmannChart_strongContraction Ω L₀ h₀ R hR b hAlt hN⟩

theorem rawHomework9_ambient_lagrangian_frame_topology (Ω : LinearMap.BilinForm ℝ V)
    (hN : Ω.Nondegenerate) (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (h₀ : BookLagrangian Ω L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1) :
    letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
    IsQuotientMap (bookLagFrameRange Ω L₀ h₀ R hR b) ∧
      ∀ F : BookLagFrames Ω L₀ h₀ R hR b, Injective (bookFrameMap Ω L₀ h₀ R hR b F.1.1 F.1.2) :=
  ⟨bookLagFrameRange_quotient Ω L₀ h₀ R hR b hN,bookGenuineLagFrames_injective Ω L₀ h₀ R hR b hN⟩

#print axioms rawHomework9_transverse_contraction_in_open_grassmann_chart
#print axioms rawHomework9_ambient_lagrangian_frame_topology
