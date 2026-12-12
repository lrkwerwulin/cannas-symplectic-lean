import CannasHarness.Chapter28ActualTopologicalAssociatedTube
import CannasHarness.Chapter28HomeomorphSmoothAtlas

/-! Explicit native smooth atlas on the ACTUAL H-orbit quotient.
The topology, relation and induced map are unchanged. Smoothness of the
actual quotient projection is proved, not included as a structure field.
This is a smooth associated tube only, not a symplectic orbit normal form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28HomeomorphSmoothAtlas
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

abbrev TubeQuotient := Quotient T.relation

def tubeOpen : TopologicalSpace.Opens M := ⟨T.neighborhood,T.neighborhood_open⟩
def normalOpen : TopologicalSpace.Opens N := ⟨T.normalDomain,T.normal_open⟩

def actualTubeHomeomorph : TubeQuotient T ≃ₜ tubeOpen T := T.identification

/-- Charts are the original manifold charts restricted to the invariant
open image and lifted through the ACTUAL quotient homeomorphism. -/
@[implicit_reducible]
def tubeChartedSpace : ChartedSpace E (TubeQuotient T) :=
  pulledChartedSpace (E := E) (actualTubeHomeomorph T)

/-- Native manifold structure on the existing quotient topology. -/
theorem tube_isManifold :
    letI := tubeChartedSpace T
    IsManifold I ∞ (TubeQuotient T) :=
  pulled_isManifold (E := E) (actualTubeHomeomorph T)

/-- Explicit genuine C∞ overlap of two quotient charts. -/
theorem tube_chart_transition (q r : TubeQuotient T) :
    letI := tubeChartedSpace T
    ContDiffOn ℝ ∞ ((chartAt E q).symm.trans (chartAt E r))
      ((chartAt E q).symm.trans (chartAt E r)).source :=
  pulledChart_transition_smooth (E := E) (actualTubeHomeomorph T) q r

/-- Same actual induced homeomorphism, now proved to be a native diffeomorphism. -/
def actualTubeDiffeomorph :
    letI := tubeChartedSpace T
    Diffeomorph I I (TubeQuotient T) (tubeOpen T) ∞ :=
  pulledDiffeomorph (E := E) (actualTubeHomeomorph T)

/-- The literal representative-to-orbit-quotient map. -/
def tubeProjection : G × normalOpen T → TubeQuotient T := Quotient.mk T.relation

/-- The original smooth group action on the actual normal slice. -/
def actualSaturationMap (z : G × normalOpen T) : M :=
  ψ.action z.1 (C.chart.symm z.2.val.val)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Native C∞ saturation, including the original G variable. -/
theorem actualSaturationMap_smooth :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I ∞ (actualSaturationMap T) := by
  have hσ : ContMDiff 𝓘(ℝ,N) I ∞ (fun v : normalOpen T ↦ C.chart.symm v.val.val) := by
    intro v
    have hv : ContMDiffAt 𝓘(ℝ,N) I ∞ (fun w : N ↦ C.chart.symm w.val) v.val :=
      (C.slice_smooth v.val (T.normal_subset v.property)).contMDiffAt
        (C.slice_domain_open.mem_nhds (T.normal_subset v.property))
    exact (contMDiffAt_subtype_iff (U := normalOpen T)).mpr hv
  exact ψ.smooth.comp (contMDiff_fst.prodMk (hσ.comp contMDiff_snd))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual projection formula: the smooth identification composed with π
is exactly the original G action, not a selected representative map. -/
theorem tubeProjection_identification (z : G × normalOpen T) :
    ((actualTubeHomeomorph T) (tubeProjection T z)).val = actualSaturationMap T z :=
  T.identification_actual z.1 z.2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The literal quotient projection is genuinely native C∞ for this atlas. -/
theorem tubeProjection_smooth :
    letI := tubeChartedSpace T
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I ∞ (tubeProjection T) := by
  letI := tubeChartedSpace T
  let F : G × normalOpen T → tubeOpen T := fun z ↦ actualTubeHomeomorph T (tubeProjection T z)
  have hF : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I ∞ F := by
    apply (ContMDiff.subtypeVal_comp_iff (tubeOpen T) F).mp
    exact (actualSaturationMap_smooth T).congr (fun z ↦ tubeProjection_identification T z)
  have hBack := (actualTubeDiffeomorph T).contMDiff_invFun.comp hF
  exact hBack.congr (fun z ↦ ((actualTubeHomeomorph T).symm_apply_apply (tubeProjection T z)).symm)

end CannasHarness.Chapter28ActualAssociatedSmoothAtlas
