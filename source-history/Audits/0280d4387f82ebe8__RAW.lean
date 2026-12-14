import CannasHarness.Chapter24ActualDirectStagedDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedDerivativeRaw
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

open Ch24ActualDirectStagedDerivative

theorem literalActualComparisonTangentIsomorphism :
    let P := {x : M // μ x = 0}
    let S := NativeDirectZeroLevelModel D E
    letI := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G P := asMulAction a
    let QD := Quotient (MulAction.orbitRel G P)
    let qD : P → QD := Quotient.mk (MulAction.orbitRel G P)
    let FD := NativeDirectOrbitModel D E
    letI := actualDirectOrbitChartedSpace ψ w μ hm hFree
    let ν := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion // ν y = 0}
    let K₂ := NativeSecondWindowLevelModel C E H
    letI := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let δ := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    letI : MulAction (G ⧸ N) Z := asMulAction δ
    let Q₂ := Quotient (MulAction.orbitRel (G ⧸ N) Z)
    let q₂ : Z → Q₂ := Quotient.mk (MulAction.orbitRel (G ⧸ N) Z)
    let F₂ := NativeSecondWindowOrbitModel C E H
    letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    let t := actualDirectToResidualZero ψ w μ hm N e hFree
    let f := actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ
    (∀ p : P, (mfderiv 𝓘(ℝ,FD) 𝓘(ℝ,F₂) f (qD p) : FD →L[ℝ] F₂).comp
         (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,FD) qD p) =
      (mfderiv 𝓘(ℝ,K₂) 𝓘(ℝ,F₂) q₂ (t p) : K₂ →L[ℝ] F₂).comp
         (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,K₂) t p)) ∧
    (∀ x : QD, Bijective (mfderiv 𝓘(ℝ,FD) 𝓘(ℝ,F₂) f x : FD →L[ℝ] F₂)) ∧
    (∀ x : QD, ∃ A : FD ≃L[ℝ] F₂, (A : FD →L[ℝ] F₂) = mfderiv 𝓘(ℝ,FD) 𝓘(ℝ,F₂) f x) :=
  ⟨actual_directStagedOrbitMap_tangent_square ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitMap_mfderiv_bijective ψ w μ hm N e hFree hN hψ,
    fun x ↦ ⟨actualDirectStagedOrbitDerivativeEquiv ψ w μ hm N e hFree hN hψ x,
      actual_directStagedOrbitDerivativeEquiv_coe ψ w μ hm N e hFree hN hψ x⟩⟩

#print axioms literalActualComparisonTangentIsomorphism
end CannasHarness.Smooth.Ch24ActualDirectStagedDerivativeRaw
