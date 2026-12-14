import CannasHarness.Chapter24ActualDirectStagedSymplectomorphism

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedSymplectomorphismRaw
open Ch22OrbitStabilizer Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction
open Ch24ActualDirectOrbitAtlas Ch24ActualDirectToResidualZero Ch24ActualDirectStagedDiffeomorph
open Ch24NativeNormalResidualDual Ch24ActualFirstLevelOrbitChart Ch24ActualFirstWindowResidualMomentFactor
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualSecondWindowSymplecticForm Ch24ActualDirectStagedSymplectomorphism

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

theorem literalSameRepresentativeActualSymplecticComparison :
    let P := {x : M // μ x = 0}
    let j₀ : P → M := Subtype.val
    let S := NativeDirectZeroLevelModel D E
    letI := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G P := asMulAction a
    let QD := Quotient (MulAction.orbitRel G P)
    let qD : P → QD := Quotient.mk (MulAction.orbitRel G P)
    let FD := NativeDirectOrbitModel D E
    letI := actualDirectOrbitChartedSpace ψ w μ hm hFree
    letI := actualDirectOrbitIsManifold ψ w μ hm hFree
    let ν := actualFirstWindowResidualMoment ψ w μ hm N e
    let Z := {y : NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion // ν y = 0}
    letI := actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
    let δ := actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
    letI : MulAction (G ⧸ N) Z := asMulAction δ
    let Q₂ := Quotient (MulAction.orbitRel (G ⧸ N) Z)
    let q₂ : Z → Q₂ := Quotient.mk (MulAction.orbitRel (G ⧸ N) Z)
    let F₂ := NativeSecondWindowOrbitModel C E H
    letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    letI := actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
    let t := actualDirectToResidualZero ψ w μ hm N e hFree
    let η₂ : SymplecticForm F₂ Q₂ := actualSecondWindowSymplecticForm ψ w μ hm N e hN hψ
    let ηD : SymplecticForm FD QD := actualDirectReducedSymplecticForm ψ w μ hm N e hFree hN hψ
    let d : QD ≃ₘ⟮𝓘(ℝ,FD),𝓘(ℝ,F₂)⟯ Q₂ :=
      actualDirectStagedOrbitDiffeomorph ψ w μ hm N e hFree hN hψ
    T2Space QD ∧ (d : QD → Q₂) ∘ qD = q₂ ∘ t ∧
      ηD.form.IsSmooth ∧ ηD.form.IsClosed ∧ ηD.form.IsNondegenerate ∧
      Form.pullback (E := S) qD ηD.form = Form.pullback (E := S) j₀ w.form ∧
      (∃! b : Form FD QD 2, Form.pullback (E := S) qD b = Form.pullback (E := S) j₀ w.form) ∧
      (∃! a : SymplecticForm FD QD,
        Form.pullback (E := S) qD a.form = Form.pullback (E := S) j₀ w.form) ∧
      Form.pullback (E := FD) d η₂.form = ηD.form := by
  letI := actualDirectOrbitChartedSpace ψ w μ hm hFree
  letI := actualDirectOrbitIsManifold ψ w μ hm hFree
  letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
  letI := actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
  have hb := (actualDirectReducedSymplecticForm ψ w μ hm N e hFree hN hψ).isSymplectic
  exact ⟨actual_directOrbitQuotient_t2 ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitDiffeomorph_projection ψ w μ hm N e hFree hN hψ,
    hb.1,hb.2.1,hb.2.2,
    actual_directReducedSymplecticForm_pullback ψ w μ hm N e hFree hN hψ,
    actual_directReducedTwoForm_existsUnique ψ w μ hm N e hFree hN hψ,
    actual_directReducedSymplecticForm_existsUnique ψ w μ hm N e hFree hN hψ,
    actual_directStagedOrbitDiffeomorph_symplectic ψ w μ hm N e hFree hN hψ⟩

#print axioms literalSameRepresentativeActualSymplecticComparison
end CannasHarness.Smooth.Ch24ActualDirectStagedSymplectomorphismRaw
