import CannasHarness.Chapter27ActualHW21OriginalMomentRankDrop

/-! Independent literal source audit for Cannas, Homework 21 (4):
constant real dependence of the original coordinate differential
one-forms implies a genuine rank-(m−1) action restriction on the same
original symplectic manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21Ineffective
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,B)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace B T := standardCircleProductChartedSpace K
local instance (j : K) : ChartedSpace (CircleProductModel {i : K // i ≠ j})
    ({i : K // i ≠ j} → Circle) := standardCircleProductChartedSpace {i : K // i ≠ j}

theorem rawOriginalHW21_4_actualCodimensionOneAction
    (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ)
    (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    (hD : ∃ x : K → ℝ, x ≠ 0 ∧ ∀ p : M,
      ((∑ i : K, x i • (mfderiv IM IR
        (fun q : M => μ q (actualStockPeriodExponentialJet (Pi.single i (1:ℝ)))) p : E →L[ℝ] ℝ)) :
          E →L[ℝ] ℝ) = 0) :
    ∃ (j : K),
      let F := {i : K // i ≠ j}
      let B' := CircleProductModel F
      let T' := F → Circle
      ∃ (ι : T' →* T) (φ : SmoothAction B' T' E M) (ν : M → B' →L[ℝ] ℝ),
        Fintype.card F = Fintype.card K - 1 ∧ Module.finrank ℝ B' = Fintype.card K - 1 ∧
        Set.range ι = {g : T | g j = 1} ∧ Topology.IsClosedEmbedding ι ∧ ContMDiff 𝓘(ℝ,B') IT ∞ ι ∧
        (∀ z : T', Injective (mfderiv 𝓘(ℝ,B') IT ι z)) ∧
        (∀ (z : T') (p : M), φ.action z p = ψ.action (ι z) p) ∧
        (∀ g : T, ∃ z : T', ∀ p : M, φ.action z p = ψ.action g p) ∧
        φ.IsSymplectic w ∧ IsMomentMap φ w ν ∧
        ∀ (p : M) (a : F → ℝ),
          ν p (actualStockPeriodExponentialJet a) =
            μ p (actualStockPeriodExponentialJet (fun i => if h : i = j then 0 else a ⟨i,h⟩)) := by
  obtain ⟨_k,j,_,_,h⟩ := hw21OriginalMomentIneffective_rankDrop ψ w μ hψ hμ hD
  refine ⟨j,hw21OffAxisEmbedding j,hw21OffAxisAction ψ j,hw21OffAxisMoment μ j,
    hw21OffAxis_card j,h.rank,h.subgroup_exact,h.closedEmbedding,h.smooth,h.immersion,
    ?_,?_,h.preserves_original_form,h.actual_moment,h.actual_moment_period⟩
  · intro z p
    rfl
  · intro g
    have hmem : ψ.action g ∈ Set.range ψ.action := mem_range_self g
    rw [← h.same_action_image] at hmem
    obtain ⟨z,hz⟩ := hmem
    exact ⟨z,fun p => congrFun hz p⟩

#print axioms rawOriginalHW21_4_actualCodimensionOneAction
