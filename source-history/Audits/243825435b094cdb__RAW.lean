import CannasHarness.Chapter06OriginalIsotopyTimeFieldEquiv
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch06ActualTimeFlow

namespace RawCannasSixIsotopyEquiv
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def NativeBookSmooth (V : ℝ → (x : M) → TangentSpace IE x) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞
    (fun z : ℝ×E => mfderiv IE IE (chartAt E p) ((chartAt E p).symm z.2)
      (V z.1 ((chartAt E p).symm z.2))) (univ×ˢ(chartAt E p).target)

omit [T2Space M] in
theorem raw_actual_isotopy_generator_no_compactness (ρ : Isotopy E M) :
    NativeBookSmooth (fun t x => mfderiv IR IE
      (fun r => ρ.atTime r ((ρ.atTime t).symm x)) t (1:ℝ)) :=
  actualNativeIsotopyGenerator_smooth_in_charts ρ

theorem raw_original_compact_isotopies_vector_fields_bijection [CompactSpace M] :
    ∃ B : Isotopy E M ≃ {V : ℝ → (x : M) → TangentSpace IE x // NativeBookSmooth V},
      (∀ (ρ : Isotopy E M) (t : ℝ) (x : M), (B ρ).1 t x=
        mfderiv IR IE (fun r => ρ.atTime r ((ρ.atTime t).symm x)) t (1:ℝ)) ∧
      (∀ V (x : M) (t : ℝ),
        MDifferentiableAt IR IE (fun r => (B.symm V).atTime r x) t ∧
        mfderiv IR IE (fun r => (B.symm V).atTime r x) t (1:ℝ)=V.1 t ((B.symm V).atTime t x)) := by
  let B : Isotopy E M ≃ {V : ActualTimeField E M // SmoothTimeFieldInCharts V} :=
    compactNativeIsotopyTimeEquiv
  refine ⟨B,(fun _ _ _ => rfl),?_⟩
  intro V x t
  exact compactNativeIsotopyTimeEquiv_symm_solves V x t

#print axioms raw_actual_isotopy_generator_no_compactness
#print axioms raw_original_compact_isotopies_vector_fields_bijection
end RawCannasSixIsotopyEquiv
