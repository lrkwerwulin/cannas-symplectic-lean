import CannasHarness.Chapter07ActualCompactWhitneyRetraction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
open CannasHarness.Chapter07ActualCompactWhitneyRetraction
open CannasHarness.Chapter07ActualCompactNearestRetraction

/-- Independent consumer: the original smooth compact manifold itself,
not merely chosen local models, lies in the retracting ambient open. The
value on the full open is uniquely the actual least-distance point. -/
theorem CompactWhitneyActualNearestRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ,F) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] :
    ∃ (n : ℕ) (e : M→EuclideanSpace ℝ (Fin n))
      (W : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n)→M),
      ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ e ∧
      IsClosedEmbedding e ∧ IsOpen W ∧ range e⊆W ∧
      ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,F) ∞ r W ∧
      r ∘ e=id ∧ ∀ q∈W,∃! a, ∀ b,dist q (e a)≤dist q (e b) := by
  obtain ⟨n,e,W,r,he,hEmb,_,hW,hRW,hr,hr0,hMin⟩ :=
    exists_actual_compact_whitney_retraction (F:=F) (M:=M)
  refine ⟨n,e,W,r,he,hEmb,hW,hRW,hr,funext hr0,?_⟩
  intro q hq
  exact ⟨r q,(hMin q hq).1,(hMin q hq).2⟩

#print axioms CompactWhitneyActualNearestRaw
