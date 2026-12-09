import CannasHarness.ActualPartialHeightGluing
import CannasHarness.BoxGlobalConnectivity

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch27ActualRegularPrefixFiberConnected

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualPartialHeightGluing
open CannasHarness.Topology.Ch27HeightBoxGluing
open CannasHarness.Chapter27SignedHeightInterval CannasHarness.Chapter27LocalHeightSigns
open CannasHarness.Chapter27PersistentLevelOverlaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

open CannasHarness.Topology.Ch27BoxGlobalConnectivity

theorem actual_regular_prefix_connected_last_fiber {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (a : I → ℝ),
      let S : Set M := {q | ∀ i, μ q (Y i) = a i}
      IsCompact S → IsPreconnected S →
      (∀ q ∈ S, ∃ L : E →L[ℝ] (I → ℝ),
        HasFDerivAt (fun y i ↦ componentInChart μ (Y i) q y) L (chartAt E q q) ∧ Surjective L) →
      let H : S → ℝ := fun q ↦ μ (q : M) X
      ∀ c ∈ Set.range H, IsConnected (H ⁻¹' {c}) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y a
  dsimp only
  intro hComp hConn hreg
  let S : Set M := {q | ∀ i, μ q (Y i) = a i}
  let H : S → ℝ := fun q ↦ μ (q : M) X
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hComp
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hConn
  have hH : Continuous H :=
    ((ContinuousLinearMap.apply ℝ ℝ X).continuous.comp hm.smooth.continuous).comp continuous_subtype_val
  exact connected_nonempty_fiber H hH
    (actual_partialLevel_heightBoxProvider n ψ w μ hm hψ X Y a hreg)

end CannasHarness.Smooth.Ch27ActualRegularPrefixFiberConnected
