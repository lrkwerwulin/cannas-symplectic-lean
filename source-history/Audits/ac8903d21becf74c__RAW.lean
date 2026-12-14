import CannasHarness.Chapter24ActualDirectToResidualZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectToResidualZeroRaw
open Ch24ActualDirectZeroLevel Ch24ActualDirectToResidualZero Ch24ActualFirstLevel
open Ch24ActualFirstLevelSubgroup Ch24NativeMomentRestriction Ch24ActualSecondWindowLevel
open Ch24NativeNormalResidualDual Ch24ActualFirstWindowResidualMomentFactor Ch22OrbitStabilizer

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

theorem literalDirectToResidualZero :
    let P := {x : M // μ x = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI : ChartedSpace S P := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let W := actualFirstWindowOpen ψ w μ hm
    let μN := restrictedMoment (C := C) N.subtype μ
    let L := {x : W // μN x.val = 0}
    let K := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (C →L[ℝ] ℝ)))
    letI : ChartedSpace K L := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
    let aN : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N e.smoothInclusion
    letI : MulAction N L := asMulAction aN
    let Q := Quotient (MulAction.orbitRel N L)
    let q : L → Q := Quotient.mk (MulAction.orbitRel N L)
    let ν : Q → H →L[ℝ] ℝ := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : Q // ν y = 0}
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let T := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (H →L[ℝ] ℝ)))
    letI : ChartedSpace T Z := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let k : P → L := actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree
    let t : P → Z := actualDirectToResidualZero ψ w μ hm N e hFree
    (fun p : P ↦ (k p).val.val) = (Subtype.val : P → M) ∧
      IsEmbedding k ∧ ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,K) ∞ k ∧
      ((Subtype.val : Z → Q) ∘ t = q ∘ k) ∧ Surjective t ∧ ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,T) ∞ t :=
  ⟨actual_directToFirstWindowLevel_ambient (C := C) ψ w μ hm N hFree,
    actual_directToFirstWindowLevel_embedding (C := C) ψ w μ hm N hFree,
    actual_directToFirstWindowLevel_smooth ψ w μ hm N e hFree,
    actual_directToResidualZero_projection ψ w μ hm N e hFree,
    actual_directToResidualZero_surjective ψ w μ hm N e hFree,
    actual_directToResidualZero_smooth ψ w μ hm N e hFree hN hψ⟩

#print axioms literalDirectToResidualZero
end CannasHarness.Smooth.Ch24ActualDirectToResidualZeroRaw

