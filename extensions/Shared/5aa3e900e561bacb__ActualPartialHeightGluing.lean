import CannasHarness.HeightBoxGluing
import CannasHarness.EveryPartialHeightBox

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch27ActualPartialHeightGluing

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27EveryPartialHeightBox
open CannasHarness.Topology.Ch27HeightBoxGluing
open CannasHarness.Chapter27SignedHeightInterval CannasHarness.Chapter27LocalHeightSigns
open CannasHarness.Chapter27PersistentLevelOverlaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A fixed partial momentum level on which the prefix is regular at every
point has the full local signed box provider for its remaining component. -/
theorem actual_partialLevel_heightBoxProvider {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (a : I → ℝ),
      let S : Set M := {q | ∀ i, μ q (Y i) = a i}
      (∀ q ∈ S, ∃ L : E →L[ℝ] (I → ℝ),
        HasFDerivAt (fun y i ↦ componentInChart μ (Y i) q y) L (chartAt E q q) ∧ Surjective L) →
      HeightBoxProvider (fun q : S ↦ μ (q : M) X) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y a
  dsimp only
  intro hreg p
  let S : Set M := {q | ∀ i, μ q (Y i) = a i}
  let q : M := p.val
  let S' : Set M := {x | ∀ i, μ x (Y i) = μ q (Y i)}
  obtain ⟨L,hL,hsur⟩ := hreg q p.prop
  have hEq : S' = S := by
    ext x
    change (∀ i, μ x (Y i) = μ q (Y i)) ↔ (∀ i, μ x (Y i) = a i)
    exact ⟨fun h i ↦ (h i).trans (p.prop i),fun h i ↦ (h i).trans (p.prop i).symm⟩
  let Box (T : Set M) : Prop := ∀ hq : q ∈ T,
    let pT : T := ⟨q,hq⟩
    let H : T → ℝ := fun t ↦ μ (t : M) X
    ∃ pos neg : Prop, ∀ W : Set T, IsOpen W → pT ∈ W →
      ∃ (U : Set T) (r : ℝ), 0 < r ∧ IsOpen U ∧ pT ∈ U ∧ U ⊆ W ∧
        IsPathConnected U ∧
        H '' U = (fun t : ℝ ↦ H pT + t) '' signedHeightInterval pos neg r ∧
        (∃ σ : ℝ → T, ContinuousOn σ (H '' U) ∧ σ (H pT) = pT ∧
          ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
        (∀ t : ℝ, {x ∈ U | H x = t}.Nonempty → IsPathConnected {x ∈ U | H x = t}) ∧
        ∀ x ∈ U, H x = H pT →
          (HasLocalRight H x ↔ pos) ∧ (HasLocalLeft H x ↔ neg)
  have hBox : Box S' := fun _ ↦ every_point_has_partial_height_box n ψ w μ hm hψ X Y q L hL hsur
  have hBox' : Box S := hEq ▸ hBox
  exact hBox' p.prop

theorem actual_partialLevel_glue_compact_slice {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (a : I → ℝ),
      let S : Set M := {q | ∀ i, μ q (Y i) = a i}
      (∀ q ∈ S, ∃ L : E →L[ℝ] (I → ℝ),
        HasFDerivAt (fun y i ↦ componentInChart μ (Y i) q y) L (chartAt E q q) ∧ Surjective L) →
      let H : S → ℝ := fun q ↦ μ (q : M) X
      ∀ (c : ℝ) (C W : Set S) (p : S), p ∈ C →
        C ⊆ H ⁻¹' {c} → IsCompact C → IsPreconnected C →
        IsOpen W → C ⊆ W →
        ∃ (O : Set S) (d : ℝ), IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ 0 < d ∧
          ∀ t, |t-c| < d → IsPreconnected (levelCut H O t) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y a
  dsimp only
  intro hreg c C W p hp hc hK hC hW hCW
  exact HeightBoxProvider.glueCompactLevel _
    (actual_partialLevel_heightBoxProvider n ψ w μ hm hψ X Y a hreg)
    c C W p hp hc hK hC hW hCW

end CannasHarness.Smooth.Ch27ActualPartialHeightGluing
