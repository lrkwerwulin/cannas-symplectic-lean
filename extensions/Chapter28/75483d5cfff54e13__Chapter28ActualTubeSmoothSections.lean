import CannasHarness.Chapter28UniformAssociatedOrbitTube

/-! Actual smooth local right sections through every original representative
of the uniform small tube. These are constructed from the retained native
product inverse; no smooth quotient or submersion witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualTubeSmoothSections
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualOrbitSliceProductInverse
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  {T : ActualTopologicalAssociatedTube ψ p C} (R : UniformOrbitProduct T)

private theorem action_smooth (g : G) : ContMDiff I I ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Translate the true local product target, using the inverse ORIGINAL action. -/
def sectionOpen (g : G) : TopologicalSpace.Opens M :=
  ⟨(ψ.action g⁻¹) ⁻¹' R.product.target,R.product.open_target.preimage (action_smooth g⁻¹).continuous⟩

def sectionCoordinates (g : G) (x : sectionOpen R g) : R.factorization.parameter × N :=
  R.product.symm (ψ.action g⁻¹ x.val)

private theorem sectionCoordinates_source (g : G) (x : sectionOpen R g) :
    sectionCoordinates R g x ∈ R.product.source := R.product.map_target x.property

/-- Explicit smooth representative through a point in a translated product image. -/
def originalSection (g : G) (x : sectionOpen R g) : G × normalOpen T :=
  (g * R.factorization.sectionMap (sectionCoordinates R g x).1,
    ⟨(sectionCoordinates R g x).2,(R.source_subset (sectionCoordinates_source R g x)).2⟩)

/-- The native original-product section is C∞ on its entire open domain. -/
theorem originalSection_smooth [LieGroup 𝓘(ℝ,D) ∞ G] (g : G) :
    ContMDiff I ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (originalSection R g) := by
  have hC : ContMDiff I 𝓘(ℝ,R.factorization.parameter × N) ∞ (sectionCoordinates R g) :=
    R.inverse_smooth.comp_contMDiff ((action_smooth g⁻¹).comp contMDiff_subtype_val) (fun x ↦ x.property)
  have h1 : ContMDiff I 𝓘(ℝ,R.factorization.parameter) ∞ (fun x ↦ (sectionCoordinates R g x).1) :=
    (contDiff_fst.contMDiff).comp hC
  have h2 : ContMDiff I 𝓘(ℝ,N) ∞ (fun x ↦ (sectionCoordinates R g x).2) :=
    (contDiff_snd.contMDiff).comp hC
  have hQ : ContMDiff I J ∞ (fun x ↦ R.factorization.sectionMap (sectionCoordinates R g x).1) :=
    R.factorization.section_smooth.comp_contMDiff h1 (fun x ↦ (R.source_subset (sectionCoordinates_source R g x)).1)
  have hN : ContMDiff I 𝓘(ℝ,N) ∞ (fun x : sectionOpen R g ↦ (originalSection R g x).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (normalOpen T) _).mp
    exact h2
  exact (contMDiff_const.mul hQ).prodMk hN

/-- Exact original-action right inverse, not just an orbitwise equality. -/
theorem originalSection_right_inverse (g : G) (x : sectionOpen R g) :
    actualSaturationMap T (originalSection R g x) = x.val := by
  have he : ψ.action (R.factorization.sectionMap (sectionCoordinates R g x).1)
      (C.chart.symm (sectionCoordinates R g x).2.val) = ψ.action g⁻¹ x.val :=
    (R.actual_formula (sectionCoordinates_source R g x)).symm.trans (R.product.right_inv x.property)
  change ψ.action (g * R.factorization.sectionMap (sectionCoordinates R g x).1)
    (C.chart.symm (sectionCoordinates R g x).2.val) = x.val
  rw [ψ.mul,he,← ψ.mul,mul_inv_cancel,ψ.one]

/-- The translated domain contains every representative's original image. -/
theorem originalSection_domain (g : G) (v : normalOpen T) :
    actualSaturationMap T (g,v) ∈ sectionOpen R g := by
  have hu := R.uniform_source v.val v.property
  have hEq := R.actual_formula hu
  have hσ : R.product (R.factorization.center,v.val) = C.chart.symm v.val.val := by
    rw [hEq]
    change ψ.action (R.factorization.sectionMap R.factorization.center) (C.chart.symm v.val.val) = _
    rw [R.factorization.section_center,ψ.one]
  change ψ.action g⁻¹ (ψ.action g (C.chart.symm v.val.val)) ∈ R.product.target
  rw [← ψ.mul,inv_mul_cancel,ψ.one,← hσ]
  exact R.product.map_source hu

/-- The constructed local section passes through the prescribed ORIGINAL
(g,v), not an unspecified other point of the same H fiber. -/
theorem originalSection_through (g : G) (v : normalOpen T) :
    originalSection R g ⟨actualSaturationMap T (g,v),originalSection_domain R g v⟩ = (g,v) := by
  have hu := R.uniform_source v.val v.property
  have hEq := R.actual_formula hu
  have hC : sectionCoordinates R g ⟨actualSaturationMap T (g,v),originalSection_domain R g v⟩ =
      (R.factorization.center,v.val) := by
    change R.product.symm (ψ.action g⁻¹ (ψ.action g (C.chart.symm v.val.val))) = _
    rw [← ψ.mul,inv_mul_cancel,ψ.one]
    have he : R.product (R.factorization.center,v.val) = C.chart.symm v.val.val := by
      rw [hEq]
      change ψ.action (R.factorization.sectionMap R.factorization.center) (C.chart.symm v.val.val) = _
      rw [R.factorization.section_center,ψ.one]
    rw [← he,R.product.left_inv hu]
  apply Prod.ext
  · change g * R.factorization.sectionMap _ = g
    rw [hC,R.factorization.section_center,mul_one]
  · apply Subtype.ext
    exact congrArg Prod.snd hC

end CannasHarness.Chapter28ActualTubeSmoothSections
