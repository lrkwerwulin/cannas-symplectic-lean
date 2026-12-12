import CannasHarness.Chapter11ViterboActualFrechetBoundaryMinimax

open Set Function Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal
open CannasHarness.Smooth
open Ch11ViterboActualFrechetBoundaryMinimax Ch11ViterboActualReducedLipschitzPS

theorem auditActualBoundaryMinimaxOnTrueFrechetDerivative
    {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace Q] [CompactSpace Q] [Nonempty Q]
    (f : E→ℝ) (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ f))
    (hPS : ∀ u : ℕ→E,Tendsto (fun n=>fderiv ℝ f (u n)) atTop (𝓝 0) →
      ∃ x : E,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ fderiv ℝ f x=0)
    (g₀ : C(Q,E)) (B : Set Q) (a b : ℝ) (hab : a<b)
    (hB : ∀z∈B,f (g₀ z)≤a) (hLink : ∀g : C(Q,E),EqOn g g₀ B→∃z,b≤f (g z)) :
    ∃ x : E,fderiv ℝ f x=0 ∧ b≤f x ∧ f x≤sSup (range (f∘g₀)) :=
  actual_viterbo_frechet_boundary_minimax_critical f hf hL hPS g₀ B a b hab hB hLink

#print axioms auditActualBoundaryMinimaxOnTrueFrechetDerivative
#print axioms actual_viterbo_native_reduction_lipschitz_and_ps
