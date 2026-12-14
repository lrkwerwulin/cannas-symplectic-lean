import CannasHarness.HW23ActualBookMovingHaarOne

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M] in
theorem raw_book_moving_is_literal_open_complement (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    ((hw23ActualBookMovingOpen h : Opens M) : Set M) =
      (MulAction.fixedPoints Circle M)ᶜ := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M] in
theorem raw_book_moving_retains_finite_nontrivial_stabilizer (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M)
    (hp : (MulAction.stabilizer Circle p : Set Circle).Finite)
    (g : Circle) (hgp : g • p = p) (hg : g ≠ 1) :
    ∃ q : hw23ActualBookMovingOpen h,
      (q : M) = p ∧ g • q = q ∧ ¬ ∀ k : Circle, k • q = q → k = 1 := by
  have hm : p ∈ hw23ActualBookMovingOpen h := by
    by_contra h0
    have hf : ∀ k : Circle, k • p = p := by
      intro k
      by_contra hk
      exact h0 ((hw23ActualBookMovingOpen_iff h p).mpr ⟨k,hk⟩)
    have hu : (MulAction.stabilizer Circle p : Set Circle) = univ := by
      ext k
      exact iff_of_true (MulAction.mem_stabilizer_iff.mpr (hf k)) (mem_univ k)
    have hfin : (univ : Set Circle).Finite := hu ▸ hp
    have hexp : InjOn Circle.exp (Icc (0:ℝ) Real.pi) :=
      Circle.exp_injOn_Icc (by linarith [Real.pi_pos])
    have hi : (Circle.exp '' Icc (0:ℝ) Real.pi).Infinite :=
      (Set.infinite_image_iff hexp).mpr (Set.Icc_infinite Real.pi_pos)
    exact hi (hfin.subset (subset_univ _))
  let q : hw23ActualBookMovingOpen h := ⟨p,hm⟩
  have hgs : g • q = q := Subtype.ext ((hw23ActualBookMoving_smul_val h g q).trans hgp)
  exact ⟨q,rfl,hgs,fun hk => hg (hk g hgs)⟩

theorem raw_book_moving_no_supplied_metric_actual_cartan_unit (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    actualCartanContraction U (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
      (hw23ActualBookMovingHaarOne h).val = 1 :=
  hw23ActualBookMovingHaarOne_insert h

#print axioms raw_book_moving_is_literal_open_complement
#print axioms raw_book_moving_retains_finite_nontrivial_stabilizer
#print axioms raw_book_moving_no_supplied_metric_actual_cartan_unit
end CannasHarness.HW23
