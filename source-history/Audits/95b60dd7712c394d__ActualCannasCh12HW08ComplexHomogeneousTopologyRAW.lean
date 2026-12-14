import CannasHarness.Chapter12HW08ActualComplexQuotientHomeomorph
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch12HW08ComplexTopology.Literal
open Ch12HW08ComplexTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_original_hw08_actual_open_window [CompleteSpace E]
    (J : ActualComplexStructure E) :
    IsOpen (actualComplexConjugacyWindow J) ∧
    J ∈ actualComplexConjugacyWindow J ∧
    ∃ sec : actualComplexConjugacyWindow J → ActualGL E, Continuous sec ∧
      ∀ K, (sec K:ActualEnd E)=(1/2:ℝ) • (1-K.1.1*J.1) ∧ sec K • J=K.1 :=
  ⟨actual_complex_conjugacy_window_open J,actual_complex_conjugacy_window_center J,
    actualComplexLocalSection J,actual_complex_local_section_continuous J,
    fun K => ⟨actual_complex_local_section_real_operator J K,actual_complex_local_section_exact J K⟩⟩

theorem raw_original_hw08_stabilizer_linear (J : ActualComplexStructure E) (A : ActualGL E) :
    letI := actualComplexModule J
    A ∈ actualComplexTopologicalStabilizer J ↔
      ∃ B : E ≃ₗ[ℂ] E, ∀ v : E, B v=(A:ActualEnd E) v :=
  actual_complex_topological_stabilizer_is_actual_complex_gl J A

theorem raw_original_hw08_full_complex_gl_identification [FiniteDimensional ℝ E]
    (J : ActualComplexStructure E) :
    letI := actualComplexModule J
    ∀ B : E ≃ₗ[ℂ] E, ∃! A : ActualGL E, A ∈ actualComplexTopologicalStabilizer J ∧
      ∀ v : E, (A:ActualEnd E) v=B v :=
  actual_complex_gl_lifts_to_unique_stabilizer J

theorem raw_original_hw08_quotient_is_actual_homeomorphism [FiniteDimensional ℝ E]
    (J : ActualComplexStructure E) :
    ∃ F : ((ActualGL E) ⧸ actualComplexTopologicalStabilizer J) ≃ₜ ActualComplexStructure E,
      ∀ (A : ActualGL E) (v : E),
        (F (QuotientGroup.mk A)).1 v=(A:ActualEnd E) (J.1 ((↑A⁻¹:ActualEnd E) v)) :=
  ⟨actualComplexOrbitHomeomorph J,actual_complex_orbit_homeomorph_exact J⟩

#print axioms raw_original_hw08_actual_open_window
#print axioms raw_original_hw08_stabilizer_linear
#print axioms raw_original_hw08_full_complex_gl_identification
#print axioms raw_original_hw08_quotient_is_actual_homeomorphism
end CannasHarness.Smooth.Ch12HW08ComplexTopology.Literal
