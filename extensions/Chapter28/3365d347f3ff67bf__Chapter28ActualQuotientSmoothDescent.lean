import CannasHarness.Chapter28ActualSmoothAssociatedTube

/-! The atlas is the genuine smooth quotient atlas: smoothness of a map
OUT of the actual quotient is equivalent to smoothness after the ACTUAL
projection. This is derived from the constructed local sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualQuotientSmoothDescent
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualQuotientLocalSections
variable {D E F G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  {T : ActualTopologicalAssociatedTube ψ p C}

/-- Genuine quotient smooth-descent criterion, using actual local sections
rather than assuming the quotient map to be a submersion. -/
theorem actual_quotient_smooth_descent (R : UniformOrbitProduct T) (f : TubeQuotient T → Y) :
    letI := tubeChartedSpace T
    ContMDiff I 𝓘(ℝ,F) ∞ f ↔
      ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,F) ∞ (f ∘ tubeProjection T) := by
  letI := tubeChartedSpace T
  constructor
  · intro hf
    exact hf.comp (tubeProjection_smooth T)
  · intro hf q
    induction q using Quotient.inductionOn with
    | h z =>
      obtain ⟨s,hs,_,hr⟩ := quotientProjection_has_right_section_germ R z
      have hComp := (hf (s (tubeProjection T z))).comp (tubeProjection T z) hs
      have he : ((f ∘ tubeProjection T) ∘ s) =ᶠ[𝓝 (tubeProjection T z)] f :=
        hr.mono (fun _ hq ↦ congrArg f hq)
      exact hComp.congr_of_eventuallyEq he.symm

end CannasHarness.Chapter28ActualQuotientSmoothDescent
