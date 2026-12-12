import CannasHarness.Chapter27ActualFullRankSourceDensity
import CannasHarness.Chapter27ActualNativeRegularSourceImagePatch
import CannasHarness.Chapter27ActualCompactDisconnectedFiberTrap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank.Raw
open Ch27ActualLatticeCensor Ch27IntegerSubtorus Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

section Native
variable {I M : Type*} [Fintype I] [DecidableEq I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Effectivity is not silently built into the compact action: the
literal nontriviality of each integer circle supplies dense regular
SOURCES, yielding true original open image patches in every open window. -/
theorem every_nonempty_original_open_window_has_true_image_patch :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ k : I → ℤ, k≠0 →
        ∃ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p) →
      ∀ U : Set M, IsOpen U → U.Nonempty →
        ∃ V : Set (I → ℝ), IsOpen V ∧ V.Nonempty ∧
          V⊆(fun p => nativeCircleDualCoordinates (μ p)) '' U := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hK U hU hn
  have hD := actual_original_full_rank_source_dense_of_no_global_lattice_circle ψ w μ hμ hK
  obtain ⟨p,hpU,hpD⟩ := hD.inter_open_nonempty U hU hn
  obtain ⟨V,hV,hVn,hVU⟩ := actual_native_dual_coordinate_open_patch μ hμ.smooth p hpD U hU hpU
  exact ⟨V,hV,⟨_,hVn⟩,hVU⟩

end Native

section Trap
variable {M Y : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The entire preimage really lies in two original disjoint open sets,
not just the parts known to be regular or a range patch. -/
theorem original_fibre_trap_has_no_overlap (f : M → Y) (hf : Continuous f)
    (c : Y) (h : ¬IsPreconnected (f ⁻¹' ({c} : Set Y))) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      ∃ B : Set Y, IsOpen B ∧ Convex ℝ B ∧ c∈B ∧ f ⁻¹' B ⊆ U∪V ∧
        (U ∩ f ⁻¹' B).Nonempty ∧ (V ∩ f ⁻¹' B).Nonempty :=
  actual_compact_disconnected_fiber_convex_trap f hf c h
end Trap

#print axioms every_nonempty_original_open_window_has_true_image_patch
#print axioms original_fibre_trap_has_no_overlap
end CannasHarness.Smooth.Ch27HigherRank.Raw
