import CannasHarness.Chapter16PotentialNaturality
import CannasHarness.Chapter13ComplexSubmanifoldComplete
import CannasHarness.Chapter13RawCompatibleMetric

/-!
# Cannas Proposition16.6 and Corollary16.7

Print94/PDF102:b007–009. Original actual submanifold statements, without
extra supplied pullback/metric hypotheses. Stronger smooth complex-linear
immersion versions are proved first; neither properness nor closed image
nor ambient integrability is needed for the potential restriction theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16ComplexRestrictionComplete
open Ch16PotentialNaturality Ch13ComplexSubmanifoldComplete Ch13RawCompatibleMetric
variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Evaluation of the unchanged actual two-form pullback. -/
theorem pullback_eval₂ (i : N → M) (α : Form E M 2) (p : N)
    (u v : TangentSpace 𝓘(ℝ,F) p) :
    Form.eval₂ (Form.pullback i α) p u v =
      Form.eval₂ α (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p u)
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v) := by
  apply congrArg (α (i p))
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A smooth complex-linear immersion preserves strict Levi positivity.
The potential/pullback identity is derived, not supplied as a premise. -/
theorem immersion_strictlyPlurisubharmonic (J : AlmostComplexStructure E M)
    (K : AlmostComplexStructure F N) (i : N → M)
    (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hInj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p))
    (hJ : ∀ (p : N) (v : TangentSpace 𝓘(ℝ,F) p),
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p (K.endomorphism p v) =
        J.endomorphism (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v))
    (ρ : M → ℝ) (hρ : IsStrictlyPlurisubharmonic J ρ) :
    IsStrictlyPlurisubharmonic K (ρ ∘ i) := by
  refine ⟨hρ.1.comp hi,?_⟩
  intro p v hv
  have hdi : mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v ≠ 0 :=
    fun hz => hv ((hInj p) (hz.trans (map_zero _).symm))
  rw [potentialForm_pullback J K i hi hJ ρ hρ.1, pullback_eval₂, hJ]
  exact hρ.2 (i p) _ hdi

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Exact unchanged Proposition16.6 type. -/
theorem proposition16_6 (J : AlmostComplexStructure E M) (K : AlmostComplexStructure F N)
    (S : ClosedSubmanifold F N E M) (ρ : M → ℝ) :
    strictlyPlurisubharmonicRestrictionStatement J K S ρ := by
  intro _ hS hρ
  exact immersion_strictlyPlurisubharmonic J K S.inclusion S.closedEmbedding.1.1
    S.closedEmbedding.1.2 hS.2 ρ hρ

/-- Actual Kähler pullback along a smooth complex-linear immersion.
The source metric is constructed from the genuine induced smooth two-form. -/
theorem complex_immersion_kahler (J : AlmostComplexStructure E M)
    (K : AlmostComplexStructure F N) (w : SymplecticForm E M) (hw : IsKahler J w)
    (hK : K.IsIntegrable) (i : N → M)
    (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hInj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p))
    (hJ : ∀ (p : N) (v : TangentSpace 𝓘(ℝ,F) p),
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p (K.endomorphism p v) =
        J.endomorphism (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v)) :
    ∃ η : SymplecticForm F N, IsKahler K η ∧ η.form = Form.pullback i w.form := by
  have hInv : ∀ p, ∀ u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap,
      J.endomorphism (i p) u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap := by
    intro p u hu
    obtain ⟨v,hv⟩ := hu
    exact ⟨K.endomorphism p v,(hJ p v).trans (congrArg (J.endomorphism (i p)) hv)⟩
  let β : Form F N 2 := Form.pullback i w.form
  have hβ : β.IsSymplectic := invariant_immersion_symplectic J w hw.compatible i hi hInj hInv
  obtain ⟨g,hg⟩ := hw.compatible
  have heval (p : N) (u v : TangentSpace 𝓘(ℝ,F) p) :
      Form.eval₂ β p u (K.endomorphism p v) =
        (g.metric (i p)).bilinear (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p u)
          (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v) := by
    rw [pullback_eval₂, hJ, hg]
  have hSym : ∀ (p : N) (u v : TangentSpace 𝓘(ℝ,F) p),
      Form.eval₂ β p u (K.endomorphism p v) = Form.eval₂ β p v (K.endomorphism p u) := by
    intro p u v
    rw [heval,heval]
    exact (g.metric (i p)).symmetric _ _
  have hPos : ∀ (p : N) (u : TangentSpace 𝓘(ℝ,F) p), u ≠ 0 →
      0 < Form.eval₂ β p u (K.endomorphism p u) := by
    intro p u hu
    rw [heval]
    exact (g.metric (i p)).positive _
      (fun hz => hu ((hInj p) (hz.trans (map_zero _).symm)))
  obtain ⟨k,hk⟩ := smoothCompatibleMetric_of_rawForm β hβ.1 K hSym hPos
  exact ⟨⟨β,hβ⟩,⟨hK,⟨k,hk⟩⟩,rfl⟩

/-- Exact unchanged Corollary16.7 type, with the actual induced Kähler form. -/
theorem corollary16_7 (J : AlmostComplexStructure E M) (K : AlmostComplexStructure F N)
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) :
    complexSubmanifoldKahlerStatement J K S w := by
  intro hw hS
  exact complex_immersion_kahler J K w hw hS.1 S.inclusion S.closedEmbedding.1.1
    S.closedEmbedding.1.2 hS.2

#print axioms immersion_strictlyPlurisubharmonic
#print axioms proposition16_6
#print axioms complex_immersion_kahler
#print axioms corollary16_7
end CannasHarness.Smooth.Ch16ComplexRestrictionComplete
