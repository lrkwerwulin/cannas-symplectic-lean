import CannasHarness.Chapter24ActualCoadjointLevelSaturation

set_option autoImplicit false
set_option warningAsError true
open Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Chapter24ActualLevelSaturation

namespace CannasRaw24Saturation

variable {G M V : Type*} [Group G] [MulAction G M] [MulAction G V]
  [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
  [TopologicalSpace M] [ContinuousSMul G M] [TopologicalSpace V] [T1Space V]

/-- Neither M nor the closed fiber is assumed compact. This asserts
literal representativewise inclusion, not an unspecified equivalence. -/
theorem literalContinuousLevelSaturation (μ : M → V) (ξ : V) (hc : Continuous μ)
    (he : ∀ (g : G) (x : M), μ (g • x) = g • μ x) :
    ∃ i : (Quotient (MulAction.orbitRel (MulAction.stabilizer G ξ) (fixedLevel μ ξ he))) ≃ₜ
        Quotient (MulAction.orbitRel G (saturatedLevel μ ξ he)),
      ∀ (x : fixedLevel μ ξ he) (y : saturatedLevel μ ξ he), x.val = y.val →
        i (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G ξ) (fixedLevel μ ξ he)) x) =
          Quotient.mk (MulAction.orbitRel G (saturatedLevel μ ξ he)) y := by
  refine ⟨fixedToSaturatedQuotientHomeomorph μ ξ he hc, ?_⟩
  intro x y h
  rw [fixedToSaturatedQuotientHomeomorph_mk]
  exact congrArg _ (Subtype.ext h)

open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeLevelSaturation
open CannasHarness.Smooth

variable {D E P K : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace D K] [LieGroup 𝓘(ℝ,D) ∞ K] [CompactSpace K]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]

omit [FiniteDimensional ℝ D] in
theorem bookActualMomentLevelSaturation (ψ : SmoothAction D K E P) (w : SymplecticForm E P)
    (μ : P → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (ξ : D →L[ℝ] ℝ) :
    letI : MulAction K P := asMulAction ψ
    letI : MulAction K (D →L[ℝ] ℝ) := actualDualAction
    Nonempty (Quotient (MulAction.orbitRel (MulAction.stabilizer K ξ)
      (fixedLevel μ ξ (nativeMomentEquivariance ψ w μ hμ))) ≃ₜ
    Quotient (MulAction.orbitRel K (saturatedLevel μ ξ (nativeMomentEquivariance ψ w μ hμ)))) :=
  ⟨nativeLevelSaturationHomeomorph ψ w μ hμ ξ⟩

#print axioms literalContinuousLevelSaturation
#print axioms bookActualMomentLevelSaturation
end CannasRaw24Saturation

