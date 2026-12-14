import CannasHarness.Chapter24ActualDirectToResidualZeroSubmersion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectToResidualZeroSubmersionRaw
open Ch24ActualDirectZeroLevel Ch24ActualDirectToResidualZero Ch24ActualFirstLevel
open Ch24ActualFirstLevelSubgroup Ch24NativeMomentRestriction Ch24ActualSecondWindowLevel
open Ch24NativeNormalResidualDual Ch24ActualFirstWindowResidualMomentFactor Ch22OrbitStabilizer
open Ch24ActualDirectToResidualZeroSubmersion Ch24ActualFirstOrbitSmoothAtlas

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

theorem literalDirectToResidualZeroSubmersion :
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
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
    let T := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (H →L[ℝ] ℝ)))
    letI : ChartedSpace T Z := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let k : P → L := actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree
    let t : P → Z := actualDirectToResidualZero ψ w μ hm N e hFree
    let j₁ : L → M := fun x ↦ x.val.val
    let i : Z → Q := Subtype.val
    let dG : D →L[ℝ] H := quotientIdentityDerivative N
    let B := (ContinuousLinearMap.compL ℝ D H ℝ).flip dG
    (∀ x : L, let J₁ : K →L[ℝ] E := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) j₁ x
      let dμ : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ (j₁ x)
      let dν : F →L[ℝ] (H →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H →L[ℝ] ℝ) ν (q x)
      let dq : K →L[ℝ] F := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,F) q x
      dμ.comp J₁ = B.comp (dν.comp dq)) ∧
    (∀ p : P, let di : T →L[ℝ] F := mfderiv 𝓘(ℝ,T) 𝓘(ℝ,F) i (t p)
      let dt : S →L[ℝ] T := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,T) t p
      let dq : K →L[ℝ] F := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,F) q (k p)
      let dk : S →L[ℝ] K := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,K) k p
      di.comp dt = dq.comp dk) ∧
    ∀ p : P, Surjective (show S →L[ℝ] T from mfderiv 𝓘(ℝ,S) 𝓘(ℝ,T) t p) :=
  ⟨actual_firstWindowMoment_tangent_factor ψ w μ hm N e hN,
    actual_directToResidualZero_tangent ψ w μ hm N e hFree hN hψ,
    actual_directToResidualZero_mfderiv_surjective ψ w μ hm N e hFree hN hψ⟩

#print axioms literalDirectToResidualZeroSubmersion
end CannasHarness.Smooth.Ch24ActualDirectToResidualZeroSubmersionRaw

