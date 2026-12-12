import CannasHarness.Chapter10ActualOriginalContactDarboux

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth
open Ch10ActualOriginalContactDarboux
theorem ActualCannasTheorem10_4LiteralRaw {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (DarbouxModel n×ℝ) M] [IsManifold 𝓘(ℝ,DarbouxModel n×ℝ) ∞ M]
    (H : ContactStructure (DarbouxModel n×ℝ) M) (p : M) :
    let I := 𝓘(ℝ,DarbouxModel n×ℝ)
    ∃ e : OpenPartialHomeomorph M (DarbouxModel n×ℝ),
      p∈e.source ∧ e p=0 ∧ ContMDiffOn I I ∞ e e.source ∧
      ContMDiffOn I I ∞ e.symm e.target ∧
      ∀ x∈e.source,∀ v : TangentSpace I x,
        let w := mfderiv I I e x v
        v∈H.hyperplanes x ↔ w.2+∑ i : Fin n,(e x).1.1 i*w.1.2 i=0 :=
  actual_cannas_contact_darboux H p
theorem ActualCannasTheorem10_4ZeroPlaqueRaw {M : Type*} [TopologicalSpace M]
    [ChartedSpace (DarbouxModel 0×ℝ) M] [IsManifold 𝓘(ℝ,DarbouxModel 0×ℝ) ∞ M]
    (H : ContactStructure (DarbouxModel 0×ℝ) M) (p : M) :
    let I := 𝓘(ℝ,DarbouxModel 0×ℝ)
    ∃ e : OpenPartialHomeomorph M (DarbouxModel 0×ℝ),
      p∈e.source ∧ e p=0 ∧ ContMDiffOn I I ∞ e e.source ∧
      ContMDiffOn I I ∞ e.symm e.target ∧ ∀ x∈e.source,∀v : TangentSpace I x,
        v∈H.hyperplanes x ↔ (mfderiv I I e x v).2=0 := by
  obtain ⟨e,he,h0,hF,hI,h⟩ := ActualCannasTheorem10_4LiteralRaw H p
  refine ⟨e,he,h0,hF,hI,?_⟩
  intro x hx v
  simpa using h x hx v
#print axioms ActualCannasTheorem10_4LiteralRaw
#print axioms ActualCannasTheorem10_4ZeroPlaqueRaw
end CannasHarness.Smooth

