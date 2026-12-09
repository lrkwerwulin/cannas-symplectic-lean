import CannasHarness.CodexAIGCChapter11ContactAnnihilatorSignedSmoothAtlas
import CannasHarness.CodexAIGCChapter25CircleTangentEquivalence
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11ContactAnnihilator
open Ch02Cotangent
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The canonical one-form on the actual punctured annihilator, not on
its orbit quotient: pull back the genuine cotangent tautological form. -/
def signedPuncturedTautological (H : ContactStructure E M) :
    letI := puncturedSignedChartedSpace H
    Form (E × ℝ) (Punctured H) 1 := by
  letI := puncturedSignedChartedSpace H
  exact tautologicalAlong H id

theorem signedPuncturedTautological_eval (H : ContactStructure E M) :
    letI := puncturedSignedChartedSpace H
    ∀ (z : Punctured H) (v : TangentSpace 𝓘(ℝ,E × ℝ) z),
      Form.eval₁ (signedPuncturedTautological H) z v =
        z.val.snd (mfderiv 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) (fun q : Punctured H => q.val.proj) z v) := by
  letI := puncturedSignedChartedSpace H
  intro z v
  exact tautologicalAlong_eval H id z
    ((puncturedSignedInclusion_contMDiff H).mdifferentiableAt (by simp)) v

theorem signedPuncturedTautological_isSmooth (H : ContactStructure E M) :
    letI := puncturedSignedChartedSpace H
    (signedPuncturedTautological H).IsSmooth := by
  letI := puncturedSignedChartedSpace H
  letI := puncturedSignedIsManifold H
  letI := Ch02Cotangent.cotangent_manifold (E := E) (M := M)
  exact Ch25Curvature.scalarOneForm_pullback_isSmooth _ (puncturedSignedInclusion_contMDiff H)
    _ tautologicalForm_isSmooth

#print axioms signedPuncturedTautological_eval
#print axioms signedPuncturedTautological_isSmooth
end CannasHarness.Smooth.Ch11ContactAnnihilator

