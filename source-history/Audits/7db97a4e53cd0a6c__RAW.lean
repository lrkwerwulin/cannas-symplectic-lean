import CannasHarness.Chapter24ActualSecondWindowReducedTwoForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology TopologicalSpace Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowReducedTwoFormRaw
open Ch24ActualSecondWindowLevel Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup
open Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstLevelOrbitChart
open Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualSecondWindowReducedTwoForm Ch24ActualFirstOrbitSymplecticForm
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

theorem literalSecondWindowReducedTwoForm :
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
    letI : IsManifold 𝓘(ℝ,F₀) ∞ Y := actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
    let ν : Y → H →L[ℝ] ℝ := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : Y // ν y = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ F₀ -
      Module.finrank ℝ (H →L[ℝ] ℝ)))
    letI : ChartedSpace S Z := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let b := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    letI : MulAction (G ⧸ N) Z := asMulAction b
    let B := Quotient (MulAction.orbitRel (G ⧸ N) Z)
    let p : Z → B := Quotient.mk (MulAction.orbitRel (G ⧸ N) Z)
    let T := EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ H))
    letI : ChartedSpace T B := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    let etaA := actualFirstOrbitSymplecticForm ψ w μ hm N e.smoothInclusion hN hψ
    let Ω : Form S Z 2 := Form.pullback (Subtype.val : Z → Y) etaA.form
    let eta₂ := actualSecondWindowReducedTwoForm ψ w μ hm N e hN hψ
    Form.pullback p eta₂ = Ω ∧ (∀ A : Form T B 2, Form.pullback p A = Ω → A = eta₂) ∧
      ∀ (z : Z) (y : B) (_ : p z = y) (U V : T) (u v : S),
        let J : S →L[ℝ] T := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,T) p z
        J u = U → J v = V → eta₂ y ![U,V] = Ω z ![u,v] := by
  have h := actual_secondWindowReducedTwoForm_pullback ψ w μ hm N e hN hψ
  refine ⟨h,?_ ,actual_secondWindowReducedTwoForm_on_tangent_lifts ψ w μ hm N e hN hψ⟩
  intro A hA
  exact (actual_secondWindowReducedTwoForm_pullback_injective ψ w μ hm N e hN hψ) (hA.trans h.symm)

#print axioms literalSecondWindowReducedTwoForm
end CannasHarness.Smooth.Ch24ActualSecondWindowReducedTwoFormRaw

