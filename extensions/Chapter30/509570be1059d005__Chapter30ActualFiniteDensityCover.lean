import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Disjointed

/-! Measurable disjoint refinement of a genuine compact
geometric chart cover, and exact local-to-global measure
gluing on a finite disjoint cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set Topology TopologicalSpace MeasureTheory Function
open scoped ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

/-- Construct actual finite Borel cells refining a compact
space's open cover, rather than assume a measurable partition. -/
theorem actual_compact_cover_finite_borel_cells {B : Type*} [TopologicalSpace B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (U : B→Opens B) (hU : ∀ b, b∈U b) :
    ∃ (k : ℕ) (b : Fin k→B) (P : Fin k→Set B),
      (∀ i, P i⊆U (b i)) ∧ (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Disjoint on P) ∧ ⋃ i, P i=univ := by
  classical
  have hCov : (univ:Set B)⊆⋃ b : B, (U b:Set B) := fun b _ => mem_iUnion.mpr ⟨b,hU b⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun b : B => (U b:Set B)) (fun b => (U b).2) hCov
  let k := Fintype.card ↥t
  let e : Fin k≃↥t := (Fintype.equivFin ↥t).symm
  let b : Fin k→B := fun i => (e i).1
  let C : Fin k→Set B := fun i => U (b i)
  let P : Fin k→Set B := disjointed C
  have hC : ⋃ i, C i=(univ:Set B) := by
    refine subset_antisymm (subset_univ _) ?_
    intro x hx
    obtain ⟨y,hy₀⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hy,h⟩ := mem_iUnion.mp hy₀
    let i := e.symm ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    change x∈(U (e i).1:Set B)
    rw [show e i=⟨y,hy⟩ from e.apply_symm_apply _]
    exact h
  have hM (i : Fin k) : MeasurableSet (P i) := by
    change MeasurableSet (disjointed C i)
    rw [disjointed_eq_inter_compl]
    exact (U (b i)).2.measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (U (b j)).2.measurableSet.compl)
  refine ⟨k,b,P,disjointed_subset C,hM,disjoint_disjointed C,?_⟩
  change ⋃ i, disjointed C i=univ
  rw [iUnion_disjointed,hC]

/-- Exact pushforward over actual disjoint measurable pieces
equals one withDensity, with no missing residual measure. -/
theorem actual_pushforward_finite_cover_density {M T : Type*} [MeasurableSpace M] [MeasurableSpace T]
    (η : Measure M) (μ : M→T) (hμ : Measurable μ) (ν : Measure T)
    {k : ℕ} (P : Fin k→Set M) (N : Set M) (hCover : ⋃ i, P i=N)
    (hMeas : ∀ i, MeasurableSet (P i)) (hDisj : Pairwise (Disjoint on P))
    (I : Set T) (g : Fin k→T→ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hLocal : ∀ i S, MeasurableSet S→
      Measure.map μ (η.restrict (P i)) S=∫⁻ t in S∩I, g i t ∂ν) :
    Measure.map μ (η.restrict N)=(ν.restrict I).withDensity (fun t => ∑ i, g i t) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hμ hS,←hCover,Measure.restrict_iUnion_apply hDisj hMeas (hμ hS),
    tsum_fintype,withDensity_apply _ hS,Measure.restrict_restrict hS]
  have h (i : Fin k) : η.restrict (P i) (μ ⁻¹' S)=∫⁻ t in S∩I, g i t ∂ν := by
    rw [←Measure.map_apply hμ hS,hLocal i S hS]
  simp_rw [h]
  rw [lintegral_finsetSum _ (fun i _ => hg i)]

#print axioms actual_compact_cover_finite_borel_cells
#print axioms actual_pushforward_finite_cover_density
end CannasHarness.Smooth.Ch30BookCircle
