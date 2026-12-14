import CannasHarness.Chapter24ActualNormalMomentFinalLevel

set_option autoImplicit false
set_option warningAsError true
open Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Chapter24ActualNormalOrbitStages

namespace CannasRaw24NormalStages

variable {G X : Type*} [Group G] [MulAction G X]
  [TopologicalSpace G] [TopologicalSpace X] [IsTopologicalGroup G] [ContinuousSMul G X]
  (N : Subgroup G) [N.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem literalStagedThenDirect :
    let F := Quotient (MulAction.orbitRel N X)
    letI : MulAction (G ⧸ N) F := residualAction N
    let q₁ := Quotient.mk (MulAction.orbitRel N X)
    let q₂ := Quotient.mk (MulAction.orbitRel (G ⧸ N) F)
    let q := Quotient.mk (MulAction.orbitRel G X)
    ∃ e : Quotient (MulAction.orbitRel (G ⧸ N) F) ≃ₜ Quotient (MulAction.orbitRel G X),
      (∀ x : X, e (q₂ (q₁ x)) = q x) ∧ (∀ x : X, e.symm (q x) = q₂ (q₁ x)) :=
  ⟨normalOrbitStagesHomeomorph N, normalOrbitStagesHomeomorph_mk N,
    normalOrbitStagesHomeomorph_symm_mk N⟩

theorem literalResidualOnFirstQuotient :
    let F := Quotient (MulAction.orbitRel N X)
    letI : MulAction (G ⧸ N) F := residualAction N
    (∀ (g : G) (x : X),
      (QuotientGroup.mk g : G ⧸ N) • Quotient.mk (MulAction.orbitRel N X) x =
        Quotient.mk (MulAction.orbitRel N X) (g • x)) ∧
    Continuous (fun p : (G ⧸ N) × F ↦ p.1 • p.2) :=
  ⟨residualAction_mk N,residualAction_jointContinuous N⟩

open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeNormalMomentStages
open CannasHarness.Smooth

variable {D E K M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace D K] [LieGroup 𝓘(ℝ,D) ∞ K]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem literalNativeSameFinalMomentLevel (ψ : SmoothAction D K E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (ξ : D →L[ℝ] ℝ)
    (hx : ∀ (g : K) (v : D), ξ (adjointAtOne (D := D) g⁻¹ v) = ξ v)
    (H : Subgroup K) [H.Normal] :
    letI : MulAction K M := asMulAction ψ
    let L := nativeFinalLevel ψ w μ hm ξ hx
    let F := Quotient (MulAction.orbitRel H L)
    letI : MulAction (K ⧸ H) F := residualAction H
    (L : Set M) = μ ⁻¹' {ξ} ∧
    Nonempty (Quotient (MulAction.orbitRel (K ⧸ H) F) ≃ₜ Quotient (MulAction.orbitRel K L)) ∧
    Continuous (fun p : (K ⧸ H) × F ↦ p.1 • p.2) :=
  ⟨rfl, ⟨nativeFinalNormalStages ψ w μ hm ξ hx H⟩,
    nativeFinalNormalResidualContinuous ψ w μ hm ξ hx H⟩

#print axioms literalStagedThenDirect
#print axioms literalResidualOnFirstQuotient
#print axioms literalNativeSameFinalMomentLevel
end CannasRaw24NormalStages

