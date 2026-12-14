import CannasHarness.Chapter24ActualDirectStagedDiffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedDiffeomorphRaw
open Ch22OrbitStabilizer Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction
open Ch24ActualDirectOrbitAtlas Ch24ActualDirectToResidualZero Ch24ActualDirectStagedOrbitBijection
open Ch24NativeNormalResidualDual Ch24ActualFirstLevelOrbitChart Ch24ActualFirstWindowResidualMomentFactor
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas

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

open Ch24ActualDirectStagedDiffeomorph

theorem literalActualDirectAndStagedDiffeomorphism :
    let P := {x : M // μ x = 0}
    letI := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G P := asMulAction a
    let QD := Quotient (MulAction.orbitRel G P)
    let qD : P → QD := Quotient.mk (MulAction.orbitRel G P)
    let FD := NativeDirectOrbitModel D E
    letI := actualDirectOrbitChartedSpace ψ w μ hm hFree
    let ν := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion // ν y = 0}
    letI := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let δ := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    letI : MulAction (G ⧸ N) Z := asMulAction δ
    let Q₂ := Quotient (MulAction.orbitRel (G ⧸ N) Z)
    let q₂ : Z → Q₂ := Quotient.mk (MulAction.orbitRel (G ⧸ N) Z)
    let F₂ := NativeSecondWindowOrbitModel C E H
    letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    let t := actualDirectToResidualZero ψ w μ hm N e hFree
    let f := actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ

    (∀ x : QD, IsLocalDiffeomorphAt 𝓘(ℝ,FD) 𝓘(ℝ,F₂) ∞ f x) ∧
    ∃ d : QD ≃ₘ⟮𝓘(ℝ,FD),𝓘(ℝ,F₂)⟯ Q₂,
      (d : QD → Q₂) = f ∧ (d : QD → Q₂) ∘ qD = q₂ ∘ t ∧
      ContMDiff 𝓘(ℝ,F₂) 𝓘(ℝ,FD) ∞ (d.symm : Q₂ → QD) ∧
      (∀ x : QD, d.symm (d x) = x) ∧ ∀ y : Q₂, d (d.symm y) = y := by
  letI := actualDirectOrbitChartedSpace ψ w μ hm hFree
  letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
  let d := actualDirectStagedOrbitDiffeomorph ψ w μ hm N e hFree hN hψ
  exact ⟨actual_directStagedOrbitMap_localDiffeomorph ψ w μ hm N e hFree hN hψ,
    d,
    actual_directStagedOrbitDiffeomorph_coe ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitDiffeomorph_projection ψ w μ hm N e hFree hN hψ,
    d.symm.contMDiff,d.symm_apply_apply,d.apply_symm_apply⟩

#print axioms literalActualDirectAndStagedDiffeomorphism
end CannasHarness.Smooth.Ch24ActualDirectStagedDiffeomorphRaw
