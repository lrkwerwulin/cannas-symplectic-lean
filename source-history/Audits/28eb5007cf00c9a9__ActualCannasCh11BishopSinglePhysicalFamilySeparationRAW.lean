import CannasHarness.Chapter11ActualBishopSinglePhysicalFamilySeparation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Independent literal instantiation with a genuinely round physical
disk map. The half-scale disjointness is checked on the actual same
family, not stipulated for this exact sample. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
open Set
open CannasHarness.Ch11ActualNearRoundBishop
  CannasHarness.Ch11ActualBishopPhysicalJoin
namespace ActualCannasCh11BishopSinglePhysicalFamilySeparationRAW

theorem raw_actual_round_family_instantiates_same_late_trace
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I] [Nonempty I]
    (p : I → ActualBoundaryUnit) (hp : Continuous p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ sigma : ℝ, 0 < sigma → sigma < δ →
      ∀ i : I, (3:ℝ)*sigma/8 < ‖sigma • (p i:ℂ)‖ := by
  let G : ℝ × ℂ → ℂ := fun q => q.1 • q.2
  have hC : ContDiff ℝ 2 G := contDiff_fst.smul contDiff_snd
  have h0 (z : ℂ) : G (0,z) = 0 := zero_smul ℝ z
  have h1 (z : ℂ) : HasDerivAt (fun t : ℝ => G (t,z)) z 0 := by
    simpa only [G,one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const z
  obtain ⟨δ,hδ,hSep⟩ := actual_single_physical_family_connected_late_boundary_separation
    (I := I) (G := G) (U := Set.univ) (V := Set.univ)
    isOpen_univ isOpen_univ (Set.subset_univ _) hC.contDiffOn
    (fun _ _ => Set.mem_univ _) (fun z _ => h0 z) (fun z _ => h1 z)
  refine ⟨δ,hδ,fun sigma hs hsδ => ?_⟩
  have hDisj (i : I) :
      G (sigma,(p i:ℂ)) ∉ Set.range (actualPhysicalDiskBoundary G (sigma/2)) := by
    rintro ⟨u,hu⟩
    have hnorm := congrArg (fun w : ℂ => ‖w‖) hu
    change ‖(sigma/2) • (u:ℂ)‖ = ‖sigma • (p i:ℂ)‖ at hnorm
    have hHalf : 0 < sigma/2 := by linarith
    rw [norm_smul,norm_smul,actual_boundary_unit_norm u,
      actual_boundary_unit_norm (p i),mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hHalf,abs_of_pos hs] at hnorm
    linarith
  exact hSep sigma hs hsδ (fun _ => sigma) p continuous_const hp
    (fun _ => Set.mem_univ _) ⟨Classical.choice ‹Nonempty I›,rfl⟩ hDisj

#print axioms raw_actual_round_family_instantiates_same_late_trace
end ActualCannasCh11BishopSinglePhysicalFamilySeparationRAW
