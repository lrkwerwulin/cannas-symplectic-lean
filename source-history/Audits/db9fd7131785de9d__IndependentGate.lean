import CannasHarness.Chapter09ActualSectionDictionary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.NativeSectionRawAudit
open Ch03NativeCotangentSection Ch03NativeSectionLagrangian Ch09ActualSectionDictionary Ch09CanonicalZeroSection
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_original_3_4 (μ : Form E M 1) : sectionPullbackTautologicalStatement μ:=proposition_3_4 μ

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_real_smooth_section (μ : Form E M 1) (hμ : μ.IsSmooth) :
    ContMDiff IE IC ∞ (cotangentSection μ):=cotangentSection_smooth μ hμ

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_literal_minus_sign (μ : Form E M 1) (hμ : μ.IsSmooth) :
    Form.pullback (E := E) (cotangentSection μ)
      (canonicalCotangentForm (E := E) (M := M))=-μ.exteriorDerivative :=section_pullback_canonical μ hμ

omit [FiniteDimensional ℝ E] in
theorem raw_noncompact_closed_embedding (μ : Form E M 1) (hμ : μ.IsSmooth) :
    IsClosedSmoothEmbedding (F := E) (E := CotangentModel E) (cotangentSection μ):=
  (sectionSubmanifold μ hμ).closedEmbedding

theorem raw_actual_lagrangian_iff_closed (μ : Form E M 1) (hμ : μ.IsSmooth) :
    IsLagrangianSubmanifold (canonicalSymplectic (F := E) (N := M)) (sectionSubmanifold μ hμ) ↔ μ.IsClosed :=
  section_lagrangian_iff_closed μ hμ

omit [T2Space M] in
theorem raw_constructed_dictionary (f : M→CM) (hf : ContMDiff IE IC ∞ f)
    (hπ : (fun z : CM=>z.proj) ∘ f=id) :
    ∃ μ : Form E M 1, μ.IsSmooth ∧ cotangentSection μ=f ∧
      (Form.pullback (E := E) f (canonicalCotangentForm (E := E) (M := M))=0 ↔ μ.IsClosed) :=
  actual_section_dictionary f hf hπ

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_no_chosen_coefficient (f : M→CM) (hf : ContMDiff IE IC ∞ f)
    (hπ : (fun z : CM=>z.proj) ∘ f=id) :
    cotangentSection (Form.pullback (E := E) f (tautologicalForm (E := E) (M := M)))=f :=
  reconstruct_actual_section f hf hπ

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_native_immersion (μ : Form E M 1) (hμ : μ.IsSmooth) (p : M) :
    Function.Injective (mfderiv IE IC (cotangentSection μ) p):=section_injective_derivative μ hμ p

#print axioms raw_original_3_4
#print axioms raw_real_smooth_section
#print axioms raw_literal_minus_sign
#print axioms raw_noncompact_closed_embedding
#print axioms raw_actual_lagrangian_iff_closed
#print axioms raw_constructed_dictionary
#print axioms raw_no_chosen_coefficient
#print axioms raw_native_immersion
end CannasHarness.Smooth.NativeSectionRawAudit
