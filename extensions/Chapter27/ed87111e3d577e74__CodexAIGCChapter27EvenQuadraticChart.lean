import CannasHarness.CodexAIGCChapter27SignatureEuclidean
import CannasHarness.CodexAIGCChapter27SignedChartSlices
import Mathlib.Topology.OpenPartialHomeomorph.Composition

open Set QuadraticMap

namespace CannasHarness.Chapter27EvenQuadraticChart

open Chapter27SignatureEuclidean Chapter27SignedChartSlices

private theorem euclidean_zero_or_rank (n : ℕ) (hn : Even n) :
    (∀ x : EuclideanSpace ℝ (Fin n), x = 0) ∨
      1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
  by_cases hz : n = 0
  · left
    subst n
    intro x
    ext i
    exact Fin.elim0 i
  · right
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    have h : 1 < n := by
      obtain ⟨j,hj⟩ := hn
      omega
    exact_mod_cast h

theorem evenQuadraticChart_exists_open_pathConnected_slices
    {X K N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (e : OpenPartialHomeomorph X (K × N)) (p : X) (hp : p ∈ e.source) (h0 : e p = 0)
    (H : X → ℝ) (Q : QuadraticForm ℝ N)
    (he : ∀ x ∈ e.source, H x - H p = Q (e x).2)
    (hQ : (associated (R := ℝ) Q).SeparatingLeft)
    (hP : Even (sigPos Q)) (hN : Even (sigNeg Q))
    (W : Set X) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  obtain ⟨F,hF⟩ := exists_signed_euclidean_coordinates Q hQ
  let A := (ContinuousLinearEquiv.refl ℝ K).prodCongr F
  let J := A.toHomeomorph.toOpenPartialHomeomorph
  have hJ : J.source = univ := rfl
  have heJ : (e.trans J).source = e.source := by
    rw [OpenPartialHomeomorph.trans_source,hJ,preimage_univ,inter_univ]
  have hp' : p ∈ (e.trans J).source := heJ.symm ▸ hp
  have hp0 : (e.trans J) p = 0 := by
    change A (e p) = 0
    rw [h0, map_zero]
  apply signedChart_exists_open_pathConnected_slices (e.trans J) p hp' hp0 H ?_
    (euclidean_zero_or_rank _ hP) (euclidean_zero_or_rank _ hN) W hW hpW
  intro x hx
  change H x - H p = ‖(F (e x).2).1‖ ^ 2 - ‖(F (e x).2).2‖ ^ 2
  rw [← hF]
  exact he x (heJ ▸ hx)

end CannasHarness.Chapter27EvenQuadraticChart
