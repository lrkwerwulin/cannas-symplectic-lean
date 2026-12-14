import CannasHarness.Chapter24ActualSecondWindowLevel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowLevelRaw
open Ch24ActualSecondWindowLevel Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup
open Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstLevelOrbitChart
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

/-- Literal first orbit relation and residual zero subtype, with the
usual value map and the derivative of the same residual moment. -/
theorem literalSecondWindowLevelGeometry :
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
    IsManifold 𝓘(ℝ,S) ∞ Z ∧ IsEmbedding j ∧ ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,F₀) ∞ j ∧
      range j = ν ⁻¹' {0} ∧
      (∀ p : Z, ∃ a : PartialDiffeomorph 𝓘(ℝ,F₀) 𝓘(ℝ,(H →L[ℝ] ℝ) × S)
          Y ((H →L[ℝ] ℝ) × S) ∞,
        p.val ∈ a.source ∧ (∀ y ∈ a.source, (a y).1 = ν y) ∧
        (chartAt S p).source = j ⁻¹' a.source ∧
        (chartAt S p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
        (∀ p' ∈ (chartAt S p).source, chartAt S p p' = (a p'.val).2) ∧
        ∀ v ∈ (chartAt S p).target, j ((chartAt S p).symm v) = a.symm (0,v)) ∧
      ∀ p : Z, let J : S →L[ℝ] F₀ := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,F₀) j p
        let Dν : F₀ →L[ℝ] (H →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,F₀) 𝓘(ℝ,H →L[ℝ] ℝ) ν p.val
        Injective J ∧ J.toLinearMap.range = Dν.toLinearMap.ker ∧
          ∃ T : S ≃L[ℝ] Dν.toLinearMap.ker, ∀ v : S, (T v).val = J v := by
  dsimp only
  let g := actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ
  refine ⟨actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ,
    g.1,g.2.1,g.2.2.1,actual_secondWindowLevel_local_split ψ w μ hm N e hN hψ,?_⟩
  intro p
  exact ⟨(g.2.2.2 p).1,(g.2.2.2 p).2,actualSecondWindowLevelTangentKernelEquiv ψ w μ hm N e hN hψ p,
    actual_secondWindowLevel_tangentKernelEquiv_apply ψ w μ hm N e hN hψ p⟩

#print axioms literalSecondWindowLevelGeometry
end CannasHarness.Smooth.Ch24ActualSecondWindowLevelRaw

