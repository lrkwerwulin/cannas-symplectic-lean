import CannasHarness.Chapter24ActualDirectZeroRadical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroRadicalRaw
open Ch22OrbitStabilizer Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction
open Ch24ActualDirectOrbitAtlas Ch24ActualDirectZeroRadical
variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

theorem literalOriginalZeroRadicalAndVertical :
    let P := {x : M // μ x = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI : ChartedSpace S P := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let j : P → M := Subtype.val
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G P := asMulAction a
    let Q := Quotient (MulAction.orbitRel G P)
    let q : P → Q := Quotient.mk (MulAction.orbitRel G P)
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ D))
    letI : ChartedSpace F Q := actualDirectOrbitChartedSpace ψ w μ hm hFree
    ∀ p : P,
      let γ : D →L[ℝ] S := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,S) (fun g : G ↦ a.action g p) 1
      let J : S →L[ℝ] F := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,F) q p
      let Ω : Form S P 2 := Form.pullback (E := S) j w.form
      {u : S | ∀ v : S, Form.eval₂ Ω p u v = 0} = range γ ∧
      J.comp γ = 0 ∧ {u : S | ∀ v : S, Form.eval₂ Ω p u v = 0} = (J.ker : Set S) :=
  fun p ↦ ⟨actual_directZeroForm_radical ψ w μ hm hFree p,
    actual_directOrbitProjection_mfderiv_comp_generator ψ w μ hm hFree p,
    actual_directOrbitProjection_radical_eq_vertical ψ w μ hm hFree p⟩

#print axioms literalOriginalZeroRadicalAndVertical
end CannasHarness.Smooth.Ch24ActualDirectZeroRadicalRaw

