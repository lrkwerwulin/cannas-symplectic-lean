import CannasHarness.Chapter17EuclideanSteinPotential
import CannasHarness.Chapter16ComplexRestrictionComplete

/-! Original Cannas17.4 forward implication: every actual properly
embedded analytic complex submanifold of C^n has a genuine native Stein
Kahler structure, from the constructed norm-square exhaustion. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17ProperComplexSubmanifoldStein
open Ch17EuclideanSteinPotential Ch16KahlerPotentialComplete Ch16ComplexRestrictionComplete
open Ch16PotentialNaturality
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Actual compact-preimage properness gives the required true
cocompact limit; no supplied exhaustion function premise. -/
theorem cocompact_of_compact_preimages {C : Type*} [TopologicalSpace C] (i : N → C)
    (hi : ∀ L : Set C, IsCompact L → IsCompact (i ⁻¹' L)) :
    Tendsto i (cocompact N) (cocompact C) :=
  hasBasis_cocompact.tendsto_right_iff.mpr fun L hL => (hi L hL).compl_mem_cocompact

/-- Stronger actual proper holomorphic immersion version. The original
potential rho=normSquare composed with i, its strict positivity, true
exhaustion, and actual Kahler metric/form are all constructed. -/
theorem proper_complex_immersion_isStein (n : ℕ) (K : AlmostComplexStructure F N)
    (hK : K.IsIntegrable) (i : N → EuclideanSpace ℂ (Fin n))
    (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) ∞ i)
    (hInj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) i p))
    (hJ : ∀ (p : N) (v : TangentSpace 𝓘(ℝ,F) p),
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) i p (K.endomorphism p v) =
        mulI (E := EuclideanSpace ℂ (Fin n))
          (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) i p v))
    (hProper : ∀ L : Set (EuclideanSpace ℂ (Fin n)), IsCompact L → IsCompact (i ⁻¹' L)) :
    ∃ w : SymplecticForm F N, IsStein K w ∧
      w.form = potentialForm K (normSquare ∘ i) ∧
      w.form = Form.pullback i (potentialForm euclideanComplexStructure normSquare) := by
  have hRho := immersion_strictlyPlurisubharmonic euclideanComplexStructure K i hi hInj hJ
    normSquare normSquare_strictlyPlurisubharmonic
  have hExhaust : Tendsto (normSquare ∘ i) (cocompact N) atTop :=
    normSquare_exhaustion.comp (cocompact_of_compact_preimages i hProper)
  obtain ⟨w,hw,hKw⟩ := proposition16_4 K (normSquare ∘ i) hK hRho
  refine ⟨w,⟨hKw,normSquare ∘ i,hRho.1,hExhaust,hw⟩,hw,?_⟩
  exact hw.trans (congrArg (fun a : Form F N 2 => a)
    (potentialForm_pullback euclideanComplexStructure K i hi hJ normSquare
      (contDiff_norm_sq ℂ).contMDiff))

/-- The precise original forward geometric assertion, for an actual
properly embedded complex submanifold and its original native complex
structure. No Stein/potential/positivity premise is supplied. -/
theorem closed_complex_submanifold_isStein (n : ℕ) (K : AlmostComplexStructure F N)
    (S : ClosedSubmanifold F N (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)))
    (hS : IsComplexInclusion euclideanComplexStructure K S) :
    ∃ w : SymplecticForm F N, IsStein K w ∧
      w.form = potentialForm K (normSquare ∘ S.inclusion) ∧
      w.form = Form.pullback S.inclusion (potentialForm euclideanComplexStructure normSquare) :=
  proper_complex_immersion_isStein n K hS.1 S.inclusion S.closedEmbedding.1.1
    S.closedEmbedding.1.2 hS.2 S.closedEmbedding.2.2

#print axioms cocompact_of_compact_preimages
#print axioms proper_complex_immersion_isStein
#print axioms closed_complex_submanifold_isStein
end CannasHarness.Smooth.Ch17ProperComplexSubmanifoldStein
