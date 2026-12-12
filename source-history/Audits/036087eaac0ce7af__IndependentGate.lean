import CannasHarness.Chapter18OriginalTopologicalContractionPrimitive

set_option autoImplicit false

open Set Filter
open scoped Topology Manifold ContDiff unitInterval

namespace CannasHarness.Smooth.Ch18TopologyRaw

open Ch18PathPrimitive Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_native_closed_one_form_has_primitive_from_only_continuous_contraction
    (a : Form E M 1) (hS : a.IsSmooth) (hC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) (p : U) (F : I × U → U) (hF : Continuous F)
    (h0 : ∀ x, F (0,x) = p) (h1 : ∀ x, F (1,x) = x) :
    ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ,E) x,
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v = a x ![v] :=
  actual_topologically_contracted_open_closed_one_form_primitive a hS hC hU
    (F:=F) ⟨hF,h0,h1⟩

theorem raw_closed_form_continuous_endpoint_homotopy_independence
    (a : Form E M 1) (hS : a.IsSmooth) (hC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) {p q : U} (γ δ : Path p q)
    (F : I × I → U) (hF : Continuous F)
    (h0 : ∀ s, F (0,s) = p) (h1 : ∀ s, F (1,s) = q)
    (hγ : ∀ t, F (t,0) = γ t) (hδ : ∀ t, F (t,1) = δ t) :
    actualContinuousPathIntegral (actualClosedOneFormLocalPotentialAtlas a hS hC hU) γ =
    actualContinuousPathIntegral (actualClosedOneFormLocalPotentialAtlas a hS hC hU) δ :=
  actual_path_integral_invariant_under_continuous_endpoint_homotopy _ γ δ F hF h0 h1 hγ hδ

theorem raw_actual_hamiltonian_on_topologically_contracted_open
    (w : SymplecticForm E M) (X : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    {U : Set M} (hU : IsOpen U) (p : U) (F : I × U → U) (hF : Continuous F)
    (h0 : ∀ x, F (0,x) = p) (h1 : ∀ x, F (1,x) = x) :
    ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ,E) x,
        Form.eval₂ w.form x (X x) v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v :=
  actual_topologically_contracted_open_hamiltonian_of_preserving_germs w X hLocal hU
    (F:=F) ⟨hF,h0,h1⟩

local notation "Whole" => (Set.univ : Set ℝ)

private noncomputable def kinkedClockContraction (z : I × Whole) : Whole :=
  ⟨max 0 (2 * (z.1 : ℝ) - 1) * (z.2 : ℝ), mem_univ _⟩

private theorem kinkedClockContraction_topological :
    ActualTopologicalContractionOn (⟨0,mem_univ _⟩ : Whole) kinkedClockContraction := by
  have ht : Continuous (fun z : I × Whole => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : I × Whole => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨((continuous_const.max ((continuous_const.mul ht).sub continuous_const)).mul hx).subtype_mk
      (fun _ => mem_univ _),?_,?_⟩
  · intro x
    apply Subtype.ext
    change max (0:ℝ) (2 * 0 - 1) * (x : ℝ) = 0
    simp
  · intro x
    apply Subtype.ext
    change max (0:ℝ) (2 * 1 - 1) * (x : ℝ) = x
    norm_num

/-- An actual piecewise-linear clock, using no smoothness premise or
smoothing theorem. The resulting primitive has the full original derivative. -/
theorem raw_real_line_primitive_via_genuine_kinked_clock
    (a : Form ℝ ℝ 1) (hS : a.IsSmooth) (hC : a.IsClosed) :
    ∃ H : ℝ → ℝ, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ H ∧ H 0 = 0 ∧
      ∀ x : ℝ, ∀ v : TangentSpace 𝓘(ℝ,ℝ) x,
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) H x v = a x ![v] := by
  obtain ⟨H,hH,h0,hD⟩ := actual_topologically_contracted_open_closed_one_form_primitive a hS hC
    isOpen_univ kinkedClockContraction_topological
  exact ⟨H,contMDiffOn_univ.mp hH,h0,fun x => hD x (mem_univ x)⟩

#print axioms raw_native_closed_one_form_has_primitive_from_only_continuous_contraction
#print axioms raw_closed_form_continuous_endpoint_homotopy_independence
#print axioms raw_actual_hamiltonian_on_topologically_contracted_open
#print axioms raw_real_line_primitive_via_genuine_kinked_clock

end CannasHarness.Smooth.Ch18TopologyRaw
