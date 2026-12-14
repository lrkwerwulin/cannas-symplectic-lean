import CannasHarness.Chapter24ActualDirectStagedOrbitBijection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedOrbitBijectionRaw
open Ch22OrbitStabilizer Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction
open Ch24ActualDirectToResidualZero Ch24ActualDirectStagedOrbitBijection
open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelOrbitChart
open Ch24NativeNormalResidualDual Ch24ActualFirstWindowResidualMomentFactor
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction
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
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)
  (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

theorem literalOriginalAndStagedOrbitBijection :
    let P := {x : M // μ x = 0}
    letI := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G P := asMulAction a
    let qD : P → Quotient (MulAction.orbitRel G P) := Quotient.mk (MulAction.orbitRel G P)
    let ν := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion // ν y = 0}
    letI := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let δ := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    letI : MulAction (G ⧸ N) Z := asMulAction δ
    let q₂ : Z → Quotient (MulAction.orbitRel (G ⧸ N) Z) :=
      Quotient.mk (MulAction.orbitRel (G ⧸ N) Z)
    let t := actualDirectToResidualZero ψ w μ hm N e hFree
    let k := actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree
    let q₁ := actualFirstLevelOrbitProjection ψ w μ hm N e.smoothInclusion
    let f := actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ
    (∀ p : P, (t p).val = q₁ (k p)) ∧
    (∀ (g : G) (p : P), t (a.action g p) = δ.action (QuotientGroup.mk g) (t p)) ∧
    (∀ x y : P, t x = t y ↔ ∃ n : N, a.action n.val y = x) ∧
    (∀ x y : P, q₂ (t x) = q₂ (t y) ↔ ∃ g : G, a.action g y = x) ∧
    Bijective f ∧ f ∘ qD = q₂ ∘ t :=
  ⟨fun _ ↦ rfl, actual_directToResidualZero_equivariant ψ w μ hm N e hFree hN hψ,
    actual_directToResidualZero_eq_iff ψ w μ hm N e hFree,
    actual_directToSecondOrbit_eq_iff ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitMap_bijective ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitMap_projection ψ w μ hm N e hFree hN hψ⟩

#print axioms literalOriginalAndStagedOrbitBijection
end CannasHarness.Smooth.Ch24ActualDirectStagedOrbitBijectionRaw

