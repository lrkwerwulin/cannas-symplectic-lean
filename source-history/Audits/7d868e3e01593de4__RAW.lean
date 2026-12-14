import CannasHarness.Chapter24ActualNormalResidualSymplectomorphism

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeNormalMomentStages
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Smooth.Ch24ActualResidualZeroStages
open CannasHarness.Smooth.Ch24ActualNormalResidualHamiltonian
open CannasHarness.Smooth.Ch24ActualNormalResidualSymplectic

namespace CannasRaw24StagesSymplectic

variable {C D E F G M A B J K S H : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]
  [ChartedSpace J (directLevelType ψ w μ hm)]
  [IsManifold 𝓘(ℝ,J) ∞ (directLevelType ψ w μ hm)]
  [ChartedSpace K (residualLevelType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,K) ∞ (residualLevelType N e ψ w μ hm)]
  [ChartedSpace S (stagedReducedType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,S) ∞ (stagedReducedType N e ψ w μ hm)]
  [ChartedSpace H (directReducedType ψ w μ hm)]
  [IsManifold 𝓘(ℝ,H) ∞ (directReducedType ψ w μ hm)]
  (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)
  (b : GivenActualFinalSmoothReductions N e ψ w μ hm r (J := J) (K := K) (S := S) (H := H))

theorem literalActualNormalStages :
    letI : MulAction G M := asMulAction ψ
    let Z := nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl)
    let R := residualZeroSubAction N e ψ w μ hm
    let toR := directZeroFirstQuotientHomeomorph N e ψ w μ hm ∘
      Quotient.mk (MulAction.orbitRel N Z)
    let qR := Quotient.mk (MulAction.orbitRel (G ⧸ N) R)
    let qZ := Quotient.mk (MulAction.orbitRel G Z)
    ∃ (f : Quotient (MulAction.orbitRel (G ⧸ N) R) ≃ₘ⟮𝓘(ℝ,S), 𝓘(ℝ,H)⟯
        Quotient (MulAction.orbitRel G Z)),
      f.toHomeomorph = residualZeroDoubleQuotientHomeomorph N e ψ w μ hm ∧
      (∀ z : Z, f (qR (toR z)) = qZ z ∧ f.symm (qZ z) = qR (toR z)) ∧
      (Form.pullback (E := S) f b.directForm.form = b.stagedForm.form) ∧
      (Form.pullback (E := H) f.symm b.stagedForm.form = b.directForm.form) := by
  refine ⟨actualStagesDiffeomorph N e ψ w μ hm r b, rfl, ?_,
    actualStagesDiffeomorph_forward_pullback N e ψ w μ hm r b,
    actualStagesDiffeomorph_inverse_pullback N e ψ w μ hm r b⟩
  intro z
  exact ⟨actualStagesDiffeomorph_mk N e ψ w μ hm r b z,
    actualStagesDiffeomorph_symm_mk N e ψ w μ hm r b z⟩

#print axioms literalActualNormalStages
end CannasRaw24StagesSymplectic
