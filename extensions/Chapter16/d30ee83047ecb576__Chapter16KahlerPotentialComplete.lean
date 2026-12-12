import CannasHarness.Chapter16IntegrablePotentialInvariant
import CannasHarness.Chapter13RawCompatibleMetric

/-! Cannas Proposition16.4, print92-93/PDF100:b011–101:b004.
The actual original native potential (1/4)d(-dρ∘J) is Kähler for an
integrable J and a smooth strictly plurisubharmonic ρ. No closedness,
(1,1) identity, smooth metric, or Hessian identity is left as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16KahlerPotentialComplete
open Ch16PotentialNaturality Ch16LocalExteriorCalculus Ch16IntegrablePotentialInvariant
  Ch13RawTwoFormPairing Ch13RawCompatibleMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual potential is smooth and closed, without integrability. -/
theorem potentialForm_smooth_closed (J : AlmostComplexStructure E M) (ρ : M → ℝ)
    (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) :
    (potentialForm J ρ).IsSmooth ∧ (potentialForm J ρ).IsClosed := by
  have hα := dComplex_isSmooth J ρ hρ
  exact smul_smooth_closed (1/4 : ℝ) (Form.exteriorDerivative (dComplex J ρ))
    (exteriorDerivative_isSmooth _ hα) (exteriorDerivative_isClosed _ hα)

/-- Integrability supplies symmetry of the genuine induced metric pairing. -/
theorem potentialForm_symmetric (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) :
    ∀ (p : M) (u v : TangentSpace 𝓘(ℝ,E) p),
      Form.eval₂ (potentialForm J ρ) p u (J.endomorphism p v) =
        Form.eval₂ (potentialForm J ρ) p v (J.endomorphism p u) := by
  intro p u v
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := potentialForm J ρ p
  have hneg (a b : E) : Form.eval₂ (potentialForm J ρ) p a (-b) =
      -Form.eval₂ (potentialForm J ρ) p a b := by
    change W ![a,-b] = -W ![a,b]
    rw [← asBilinear_apply W a (-b),← asBilinear_apply W a b,map_neg]
  have h := potentialForm_invariant J hJ ρ hρ p u (J.endomorphism p v)
  rw [J.square_neg,hneg] at h
  exact h.symm.trans (twoForm_swap W v (J.endomorphism p u)).symm

variable [FiniteDimensional ℝ E]
/-- Full exact unchanged Proposition16.4 type. -/
theorem proposition16_4 (J : AlmostComplexStructure E M) (ρ : M → ℝ) :
    strictlyPlurisubharmonicKahlerStatement J ρ := by
  intro hJ hρ
  let β := potentialForm J ρ
  have hSC := potentialForm_smooth_closed J ρ hρ.1
  have hND : β.IsNondegenerate := by
    intro p u hRad
    by_contra hu
    have hPos := hρ.2 p u hu
    rw [hRad (J.endomorphism p u)] at hPos
    exact lt_irrefl (0 : ℝ) hPos
  let w : SymplecticForm E M := ⟨β,hSC.1,hSC.2,hND⟩
  obtain ⟨g,hg⟩ := smoothCompatibleMetric_of_rawForm β hSC.1 J
    (potentialForm_symmetric J hJ ρ hρ.1) hρ.2
  exact ⟨w,rfl,⟨hJ,⟨g,hg⟩⟩⟩

#print axioms potentialForm_smooth_closed
#print axioms potentialForm_symmetric
#print axioms proposition16_4
end CannasHarness.Smooth.Ch16KahlerPotentialComplete
