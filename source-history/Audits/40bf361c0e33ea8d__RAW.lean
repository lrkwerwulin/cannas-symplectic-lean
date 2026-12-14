import CannasHarness.Chapter24ActualSecondWindowResidualAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowResidualActionRaw
open Ch24ActualSecondWindowLevel Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup
open Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstWindowResidualSmoothAction Ch24ActualSecondWindowResidualAction
open Ch22OrbitStabilizer

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)
  (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

theorem literalSecondWindowResidualAction :
    let L := NativeFirstWindowLevel (C := C) ψ w μ hm N
    let K := EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
      Module.finrank ℝ (C →L[ℝ] ℝ)))
    letI : ChartedSpace K L := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
    let aN : SmoothAction C N K L :=
      actualFirstLevelSubgroupSmoothAction ψ w μ hm N e.smoothInclusion
    letI : MulAction N L := asMulAction aN
    let Y := Quotient (MulAction.orbitRel N L)
    let F₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    letI : ChartedSpace F₀ Y := actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
    let ν : Y → H →L[ℝ] ℝ := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : Y // ν y = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ F₀ -
      Module.finrank ℝ (H →L[ℝ] ℝ)))
    letI : ChartedSpace S Z := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let j : Z → Y := Subtype.val
    let a := actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
    let b := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    (∀ (g : G ⧸ N) (z : Z), j (b.action g z) = a.action g (j z)) ∧
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,S)) 𝓘(ℝ,S) ∞
      (fun p : (G ⧸ N) × Z ↦ b.action p.1 p.2) ∧
    (∀ (g : G ⧸ N) (z : Z), b.action g z = z → g = 1) ∧
    IsProperMap (fun p : (G ⧸ N) × Z ↦ (b.action p.1 p.2,p.2)) ∧
    ∀ (X : H) (z : Z), (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,F₀) j z) (b.fundamental X z) =
      a.fundamental X (j z) := by
  letI := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
  exact ⟨actual_secondWindowResidualAction_inclusion ψ w μ hm N e hN hψ,
    (actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ).smooth,
    actual_secondWindowResidualAction_free ψ w μ hm N e hN hψ,
    actual_secondWindowResidualAction_proper ψ w μ hm N e hN hψ,
    actual_secondWindowResidualAction_generator ψ w μ hm N e hN hψ⟩

#print axioms literalSecondWindowResidualAction
end CannasHarness.Smooth.Ch24ActualSecondWindowResidualActionRaw

