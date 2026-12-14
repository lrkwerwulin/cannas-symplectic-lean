import CannasHarness.HW23ActualStockCircleOrbitQuotientWindow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace HW23Raw
open CannasHarness.HW23 CannasHarness.Smooth.Ch30ActualNativeOrbitWindow

theorem cannas_HW23_2c_original_circle_principal_local_quotient_window
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : Circle × M => gp.1 • gp.2)) (p : M)
    (hf : ∀ a : Circle, a • p = p → a = 1) :
    ∃ W : ActualStockFreeCircleWindow (E:=E) p,
      W.sliceSection W.origin = p ∧
      Module.finrank ℝ W.normal = Module.finrank ℝ E - 1 ∧
      (∀ (a g : Circle) (x : W.slice), (W.product (a*g,x)).val = a • (W.product (g,x)).val) ∧
      IsOpenEmbedding W.orbitAnchor ∧
      range W.orbitAnchor =
        Quotient.mk (MulAction.orbitRel Circle M) '' (W.target : Set M) ∧
      (∀ x : W.target,
        W.orbitAnchor (W.orbitCoordinate x) = Quotient.mk (MulAction.orbitRel Circle M) x.val) ∧
      (letI : ChartedSpace W.normal W.base :=
        TopologicalSpace.Opens.instChartedSpace (H:=W.normal) W.base
       letI : ChartedSpace W.normal W.slice :=
        actualNativeTwoOpenLevelsChart (E:=W.normal) W.outer W.slice
       letI : ChartedSpace E W.target :=
        TopologicalSpace.Opens.instChartedSpace (H:=E) W.target
       ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W.normal) ∞ W.orbitCoordinate ∧
       ContMDiff 𝓘(ℝ,W.normal) 𝓘(ℝ,E) ∞ W.sliceSection) := by
  letI : ContinuousSMul Circle M := ⟨h.continuous⟩
  obtain ⟨W⟩ := exists_hw23ActualStockFreeCircleWindow h p hf
  exact ⟨W,W.center,W.normal_finrank,W.phase,W.orbitAnchor_openEmbedding,
    W.orbitAnchor_range,W.orbitCoordinate_exact,W.orbitCoordinate_smooth,W.section_smooth⟩

#print axioms cannas_HW23_2c_original_circle_principal_local_quotient_window
end HW23Raw
