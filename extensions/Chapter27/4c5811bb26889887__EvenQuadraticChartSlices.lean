import CannasHarness.SignedNormalBlocks
import CannasHarness.CodexAIGCChapter27SignedChartSlices
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
noncomputable section
open Set QuadraticMap QuadraticForm

namespace CannasHarness.Topology.Ch27EvenQuadraticChartSlices

open CannasHarness.Linear.Ch27SignedNormalBlocks
open CannasHarness.Chapter27SignedChartSlices

variable {X K N : Type*} [TopologicalSpace X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A real, nondegenerate normal quadratic model of even positive and
negative signatures has arbitrarily small relatively open level patches
with path-connected nonempty slices. -/
theorem evenQuadraticChart_slices
    (c : OpenPartialHomeomorph X (K × N)) (p : X) (hp : p ∈ c.source) (h0 : c p = 0)
    (H : X → ℝ) (Q : QuadraticForm ℝ N)
    (hQ : (associated (R := ℝ) Q).SeparatingLeft)
    (hpos : Even (sigPos Q)) (hneg : Even (sigNeg Q))
    (hH : ∀ x ∈ c.source, H x - H p = Q (c x).2)
    (W : Set X) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  obtain ⟨f, hf⟩ := signedBlocks Q hQ
  let g := (ContinuousLinearEquiv.refl ℝ K).prodCongr f
  let d := c.trans g.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : d.source = c.source := by simp [d]
  have hdp : p ∈ d.source := by rwa [hsrc]
  have hd0 : d p = 0 := by
    change g (c p) = 0
    rw [h0, map_zero]
  refine signedChart_exists_open_pathConnected_slices d p hdp hd0 H ?_
    (evenBlockZeroOrLarge _ hpos) (evenBlockZeroOrLarge _ hneg) W hW hpW
  intro x hx
  rw [hsrc] at hx
  exact (hH x hx).trans (hf (c x).2)

end CannasHarness.Topology.Ch27EvenQuadraticChartSlices
