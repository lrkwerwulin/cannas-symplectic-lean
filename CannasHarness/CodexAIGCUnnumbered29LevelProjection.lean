import CannasHarness.CodexAIGCUnnumbered29LevelSmoothAtlas
import CannasHarness.CodexAIGCUnnumbered29SmoothAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # The smooth, split-surjective Delzant projection
Cannas da Silva, physical PDF 189:b008, for the literal level and quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

namespace CannasHarness.Delzant
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Z" => zeroLevel v bounds
local notation "Q" => ch29KernelOrbitQuotient v bounds
local notation "X" => Ch29LevelModel n d
local notation "Y" => (Fin n → ℂ)
local notation "I₀" => 𝓘(ℝ,X)
local notation "J₀" => 𝓘(ℝ,Y)
local notation "q" => Quotient.mk (ch29KernelOrbitSetoid v bounds)

/-- The point-orbit projection in the actual refined level and quotient
charts is independent of all stereographic phase coordinates. -/
theorem ch29LevelProjection_chart_fst (a : Ch29LevelChartData v bounds)
    (z : Z) (hz : z ∈ (ch29LevelPartialHomeomorph a).source) :
    q z ∈ (ch29VertexPartialHomeomorph a.vertex).source ∧
    ch29VertexPartialHomeomorph a.vertex (q z) = (ch29LevelPartialHomeomorph a z).1 := by
  let c := a.vertex
  have hf := hz
  rw [ch29LevelPartialHomeomorph, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_source] at hf
  have htar : z ∈ (ch29LevelSrcInclusion c).target := hf.1.1
  have hU : z ∈ ch29NonzeroPhasePatch v bounds c.face := by
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at htar
    exact htar
  have hsub : (ch29LevelSrcInclusion c).symm z = ⟨z,hU⟩ := by
    apply Subtype.ext
    exact (ch29LevelSrcInclusion c).right_inv htar
  have hq : q z ∈ ch29VertexQuotientPatch v bounds c.face := ⟨z,hU,rfl⟩
  refine ⟨by rwa [ch29VertexPartialHomeomorph_source], ?_⟩
  change ch29VertexPartialHomeomorph c (q z) = _
  rw [ch29VertexPartialHomeomorph_apply c (q z) hq]
  rw [ch29LevelPartialHomeomorph, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    OpenPartialHomeomorph.prod_apply, hsub]
  change (ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec ⟨q z,hq⟩).1 =
    (ch29VertexLevelProductHomeomorph v bounds c.face c.basis c.basis_spec ⟨z,hU⟩).1.1
  exact congrArg Subtype.val (ch29VertexLevelProduct_quotient_fst v bounds c.face c.basis c.basis_spec ⟨z,hU⟩)

/-- The projection between the existing manifold structures is smooth. -/
theorem ch29LevelProjection_contMDiff
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    ContMDiff I₀ J₀ ∞ (q : Z → Q) := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  intro z
  obtain ⟨a,ha⟩ := ch29LevelPartialHomeomorph_cover hD hF z
  let p := ch29LevelPartialHomeomorph a
  let c := ch29VertexPartialHomeomorph a.vertex
  have hpA : p ∈ IsManifold.maximalAtlas I₀ ∞ Z := IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  have hcA : c ∈ IsManifold.maximalAtlas J₀ ∞ Q := IsManifold.subset_maximalAtlas ⟨a.vertex,rfl⟩
  obtain ⟨hz,he⟩ := ch29LevelProjection_chart_fst a z ha
  have hcS := contMDiffAt_symm_of_mem_maximalAtlas hcA (c.map_source hz)
  have hp := contMDiffAt_of_mem_maximalAtlas hpA ha
  have hpr : ContMDiff I₀ J₀ ∞ (fun w : X ↦ w.1) := (contDiff_fst (𝕜 := ℝ)).contMDiff
  have hf : ContMDiffAt I₀ J₀ ∞ (fun y : Z ↦ (p y).1) z := (hpr (p z)).comp z hp
  rw [he] at hcS
  apply (hcS.comp z hf).congr_of_eventuallyEq
  filter_upwards [p.open_source.mem_nhds ha] with y hy
  obtain ⟨hy',he'⟩ := ch29LevelProjection_chart_fst a y hy
  change q y = c.symm (p y).1
  rw [← he', c.left_inv hy']

#print axioms ch29LevelProjection_chart_fst
#print axioms ch29LevelProjection_contMDiff

/-- A smooth local right inverse through every specified point of the level:
fix its stereographic phase coordinates and vary only the quotient chart. -/
theorem ch29LevelProjection_localSection
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) (z : Z) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    ∃ s : Q → Z, s (q z) = z ∧ ContMDiffAt J₀ I₀ ∞ s (q z) ∧
      (q : Z → Q) ∘ s =ᶠ[𝓝 (q z)] id := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  obtain ⟨a,ha⟩ := ch29LevelPartialHomeomorph_cover hD hF z
  let p := ch29LevelPartialHomeomorph a
  let c := ch29VertexPartialHomeomorph a.vertex
  have hpA : p ∈ IsManifold.maximalAtlas I₀ ∞ Z := IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  have hcA : c ∈ IsManifold.maximalAtlas J₀ ∞ Q := IsManifold.subset_maximalAtlas ⟨a.vertex,rfl⟩
  obtain ⟨hz,he⟩ := ch29LevelProjection_chart_fst a z ha
  let r (y : Q) : X := (c y, (p z).2)
  have hr₀ : r (q z) = p z := Prod.ext he rfl
  have hrT : r (q z) ∈ p.target := hr₀ ▸ p.map_source ha
  have hr : ContMDiffAt J₀ I₀ ∞ r (q z) := by
    have hcc : ContMDiffAt J₀ J₀ ∞ c (q z) := contMDiffAt_of_mem_maximalAtlas hcA hz
    have hconst : ContDiff ℝ ∞ (fun w : Y ↦ (w, (p z).2)) :=
      contDiff_id.prodMk contDiff_const
    have hh : ContMDiff J₀ I₀ ∞ (fun w : Y ↦ (w, (p z).2)) := hconst.contMDiff
    exact (hh (c (q z))).comp (q z) hcc
  let s : Q → Z := p.symm ∘ r
  refine ⟨s, ?_, (contMDiffAt_symm_of_mem_maximalAtlas hpA hrT).comp (q z) hr, ?_⟩
  · change p.symm (r (q z)) = z
    rw [hr₀, p.left_inv ha]
  · filter_upwards [c.open_source.mem_nhds hz, hr.continuousAt (p.open_target.mem_nhds hrT)]
      with y hy hyr
    have hs : s y ∈ p.source := p.map_target hyr
    obtain ⟨hqs,hfst⟩ := ch29LevelProjection_chart_fst a (s y) hs
    change q (s y) = y
    apply c.injOn hqs hy
    rw [hfst]
    change (p (p.symm (r y))).1 = c y
    rw [p.right_inv hyr]

/-- The actual manifold derivative of the point-orbit projection is
split surjective at every level point. -/
theorem ch29LevelProjection_mfderiv_split
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) (z : Z) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    ∃ L : Y →L[ℝ] X,
      (mfderiv I₀ J₀ (q : Z → Q) z).comp L = ContinuousLinearMap.id ℝ Y := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  obtain ⟨s,hs,hd,he⟩ := ch29LevelProjection_localSection hD hF z
  refine ⟨mfderiv J₀ I₀ s (q z), ?_⟩
  have H := he.mfderiv_eq (I := J₀) (I' := J₀)
  rw [mfderiv_comp (q z) ((ch29LevelProjection_contMDiff hD hF).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp)), hs, mfderiv_id] at H
  exact H

#print axioms ch29LevelProjection_localSection
#print axioms ch29LevelProjection_mfderiv_split

end CannasHarness.Delzant
