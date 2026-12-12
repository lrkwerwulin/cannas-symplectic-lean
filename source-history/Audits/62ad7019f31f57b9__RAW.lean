import CannasHarness.Chapter13ActualHomework9PositiveMetrics

set_option autoImplicit false
set_option warningAsError true

open Set Function Module Topology
open CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

theorem rawHomework9_all_positive_inner_products_convex_contraction (b : Basis ι ℝ V) :
    letI : TopologicalSpace (BookPositiveMetrics V) := bookMetricMatrixTopology b
    Convex ℝ {G : LinearMap.BilinForm ℝ V | (∀ x y, G x y=G y x) ∧
      ∀ x, x≠0 → 0<G x x} ∧
    ∃ G₀ : BookPositiveMetrics V, ∃ H : Set.Icc (0:ℝ) 1 × BookPositiveMetrics V →
        BookPositiveMetrics V,
      Continuous H ∧ (∀ G, H (⟨0,le_rfl,zero_le_one⟩,G)=G) ∧
      (∀ G, H (⟨1,zero_le_one,le_rfl⟩,G)=G₀) ∧ ∀ t, H (t,G₀)=G₀ :=
  ⟨bookPositiveMetricConvex,bookPositiveMetrics_strongContraction b⟩

#print axioms rawHomework9_all_positive_inner_products_convex_contraction
