import CannasHarness.Chapter28ActualTubeSmoothSections

/-! Native C∞ local sections of the ACTUAL associated quotient projection,
through every prescribed representative. The base topology and native H
orbit relation are unchanged. No symplectic model is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualQuotientLocalSections
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualTubeSmoothSections
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  {T : ActualTopologicalAssociatedTube ψ p C} (R : UniformOrbitProduct T)

def quotientSectionOpen (g : G) : TopologicalSpace.Opens (TubeQuotient T) :=
  ⟨(fun q ↦ (actualTubeHomeomorph T q).val) ⁻¹' sectionOpen R g,
    (sectionOpen R g).isOpen.preimage (continuous_subtype_val.comp (actualTubeHomeomorph T).continuous)⟩

def quotientSection (g : G) (q : quotientSectionOpen R g) : G × normalOpen T :=
  originalSection R g ⟨(actualTubeHomeomorph T q.val).val,q.property⟩

/-- These are actual local representative sections, proved smooth. -/
theorem quotientSection_smooth [LieGroup 𝓘(ℝ,D) ∞ G] (g : G) :
    letI := tubeChartedSpace T
    ContMDiff I ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (quotientSection R g) := by
  letI := tubeChartedSpace T
  have hJ : ContMDiff I I ∞ (fun q : quotientSectionOpen R g ↦ (actualTubeHomeomorph T q.val).val) :=
    contMDiff_subtype_val.comp ((actualTubeDiffeomorph T).contMDiff_toFun.comp contMDiff_subtype_val)
  have hInto : ContMDiff I I ∞ (fun q : quotientSectionOpen R g ↦
      (⟨(actualTubeHomeomorph T q.val).val,q.property⟩ : sectionOpen R g)) :=
    (ContMDiff.subtypeVal_comp_iff (sectionOpen R g) _).mp hJ
  exact (originalSection_smooth R g).comp hInto

/-- Exact π∘s inclusion on the genuine open quotient domain. -/
theorem quotientSection_right_inverse (g : G) (q : quotientSectionOpen R g) :
    tubeProjection T (quotientSection R g q) = q.val := by
  apply (actualTubeHomeomorph T).injective
  apply Subtype.ext
  exact (tubeProjection_identification T _).trans (originalSection_right_inverse R g _)

/-- Cover includes every original representative, not merely the zero orbit. -/
theorem quotientSection_domain (g : G) (v : normalOpen T) :
    tubeProjection T (g,v) ∈ quotientSectionOpen R g := by
  change (actualTubeHomeomorph T (tubeProjection T (g,v))).val ∈ sectionOpen R g
  rw [tubeProjection_identification]
  exact originalSection_domain R g v

/-- The local quotient section goes through the prescribed (g,v). -/
theorem quotientSection_through (g : G) (v : normalOpen T) :
    quotientSection R g ⟨tubeProjection T (g,v),quotientSection_domain R g v⟩ = (g,v) := by
  unfold quotientSection
  have hx : (⟨(actualTubeHomeomorph T (tubeProjection T (g,v))).val,quotientSection_domain R g v⟩ : sectionOpen R g) =
      ⟨actualSaturationMap T (g,v),originalSection_domain R g v⟩ := Subtype.ext (tubeProjection_identification T (g,v))
  rw [hx]
  exact originalSection_through R g v

/-- Smooth local right sections exist at EVERY representative of this
constructed uniform tube. This is stronger than smooth π alone. -/
theorem quotientProjection_has_local_sections [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T) (z : G × normalOpen T) :
    letI := tubeChartedSpace T
    ∃ (U : TopologicalSpace.Opens (TubeQuotient T)) (hz : tubeProjection T z ∈ U)
      (s : U → G × normalOpen T),
      ContMDiff I ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ s ∧
      s ⟨tubeProjection T z,hz⟩ = z ∧ ∀ q, tubeProjection T (s q) = q.val := by
  letI := tubeChartedSpace T
  exact ⟨quotientSectionOpen R z.1,quotientSection_domain R z.1 z.2,quotientSection R z.1,
    quotientSection_smooth R z.1,quotientSection_through R z.1 z.2,quotientSection_right_inverse R z.1⟩

/-- A total germ of the same smooth local right section, useful for native
derivatives; the arbitrary extension outside the open domain is not claimed smooth. -/
theorem quotientProjection_has_right_section_germ [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T) (z : G × normalOpen T) :
    letI := tubeChartedSpace T
    ∃ s : TubeQuotient T → G × normalOpen T,
      ContMDiffAt I ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ s (tubeProjection T z) ∧
      s (tubeProjection T z) = z ∧ (tubeProjection T ∘ s) =ᶠ[𝓝 (tubeProjection T z)] id := by
  classical
  letI := tubeChartedSpace T
  obtain ⟨U,hz,s,hs,hthrough,hright⟩ := quotientProjection_has_local_sections R z
  let f : TubeQuotient T → G × normalOpen T := fun q ↦ if hq : q ∈ U then s ⟨q,hq⟩ else z
  have hRestr : (fun q : U ↦ f q.val) = s := by
    funext q
    exact dif_pos q.property
  have hf : ContMDiffAt I ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ f (tubeProjection T z) := by
    apply (contMDiffAt_subtype_iff (U := U) (x := ⟨tubeProjection T z,hz⟩)).mp
    rw [hRestr]
    exact hs.contMDiffAt
  refine ⟨f,hf,?_,?_⟩
  · exact (dif_pos hz).trans hthrough
  · filter_upwards [U.isOpen.mem_nhds hz] with q hq
    exact (congrArg (tubeProjection T) (dif_pos hq)).trans (hright ⟨q,hq⟩)

end CannasHarness.Chapter28ActualQuotientLocalSections
