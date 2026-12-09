import CannasHarness.CodexAIGCUnnumbered29LevelProduct
import CannasHarness.CodexAIGCUnnumbered29VertexAtlas
import CannasHarness.CodexAIGCUnnumbered29TorusSmooth

/-! # Explicit Euclidean charts on the literal Delzant zero level
Cannas da Silva, physical PDF 189:b006. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Delzant
open Set Topology ChartedSpace
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

abbrev Ch29LevelModel (n d : ℕ) :=
  (Fin n → ℂ) × (Fin (d - n) → EuclideanSpace ℝ (Fin 1))

def ch29LevelComplementEquiv (f : Fin n ↪ Fin d) :
    {j : Fin d // j ∉ Set.range f} ≃ Fin (d - n) := by
  classical
  apply Fintype.equivOfCardEq
  rw [show Fintype.card {j : Fin d // j ∉ Set.range f} =
      Fintype.card (↥((Set.range f)ᶜ)) from rfl, Fintype.card_compl_set,
    Fintype.card_range f, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

structure Ch29LevelChartData (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) where
  vertex : Ch29VertexChartData v bounds
  pole : Fin (d - n) → Circle

variable (c : Ch29VertexChartData v bounds)
local notation "U₀" => ch29NonzeroPhasePatch v bounds c.face
local notation "W₀" => ch29SliceCoordinateDomain v bounds c.face c.basis c.basis_spec
local notation "T₀" => (Fin (d-n) → Circle)

def ch29LevelDomainOpens : TopologicalSpace.Opens (zeroLevel v bounds) :=
  ⟨U₀, ch29NonzeroPhasePatch_isOpen v bounds c.face⟩

private theorem retained_zero : (0 : Fin n → ℂ) ∈ W₀ :=
  ch29Zero_mem_sliceCoordinateDomain v bounds c.face c.basis c.basis_spec c.point c.extreme.1 c.active

def ch29LevelParamHomeomorph : U₀ ≃ₜ W₀ × T₀ :=
  (ch29VertexLevelProductHomeomorph v bounds c.face c.basis c.basis_spec).trans
    ((Homeomorph.refl W₀).prodCongr (Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) (ch29LevelComplementEquiv c.face)))

def ch29LevelSrcInclusion : OpenPartialHomeomorph U₀ (zeroLevel v bounds) := by
  letI : Nonempty (ch29LevelDomainOpens c) := ⟨(ch29LevelParamHomeomorph c).symm (⟨0, retained_zero c⟩, fun _ ↦ 1)⟩
  exact (ch29LevelDomainOpens c).openPartialHomeomorphSubtypeCoe inferInstance

def ch29LevelRetainedInclusion : OpenPartialHomeomorph W₀ (Fin n → ℂ) := by
  letI : Nonempty (ch29VertexTargetOpens c) := ⟨⟨0, retained_zero c⟩⟩
  exact (ch29VertexTargetOpens c).openPartialHomeomorphSubtypeCoe inferInstance

def ch29LevelPhaseChart (pole : T₀) :
    OpenPartialHomeomorph T₀ (Fin (d - n) → EuclideanSpace ℝ (Fin 1)) := by
  letI := finrank_real_complex_fact'
  exact OpenPartialHomeomorph.pi (fun j ↦ stereographic' 1 (pole j))

theorem ch29LevelPhaseChart_source (pole : T₀) (t : T₀) :
    t ∈ (ch29LevelPhaseChart (n := n) (d := d) pole).source ↔ ∀ j, t j ≠ pole j := by
  letI := finrank_real_complex_fact'
  change (∀ j ∈ (univ : Set (Fin (d - n))), t j ∈ (stereographic' 1 (pole j)).source) ↔ _
  simp only [mem_univ, true_implies, stereographic'_source]
  rfl

def ch29LevelPartialHomeomorph (a : Ch29LevelChartData v bounds) :
    OpenPartialHomeomorph (zeroLevel v bounds) (Ch29LevelModel n d) :=
  ((ch29LevelSrcInclusion a.vertex).symm.trans
    (ch29LevelParamHomeomorph a.vertex).toOpenPartialHomeomorph).trans
      ((ch29LevelRetainedInclusion a.vertex).prod (ch29LevelPhaseChart a.pole))

theorem ch29LevelPartialHomeomorph_mem (a : Ch29LevelChartData v bounds)
    (z : zeroLevel v bounds) (hz : z ∈ ch29NonzeroPhasePatch v bounds a.vertex.face)
    (ht : ∀ j, (ch29LevelParamHomeomorph a.vertex ⟨z,hz⟩).2 j ≠ a.pole j) :
    z ∈ (ch29LevelPartialHomeomorph a).source := by
  unfold ch29LevelPartialHomeomorph
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  have htar : z ∈ (ch29LevelSrcInclusion a.vertex).target := by
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hz
  have he : (ch29LevelSrcInclusion a.vertex).symm z = ⟨z,hz⟩ := by
    apply Subtype.ext
    exact (ch29LevelSrcInclusion a.vertex).right_inv htar
  simp only [OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, htar, true_and, he, OpenPartialHomeomorph.prod_source]
  exact ⟨mem_univ _, (ch29LevelPhaseChart_source _ _).mpr ht⟩

theorem ch29LevelPartialHomeomorph_cover
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : zeroLevel v bounds) :
    ∃ a : Ch29LevelChartData v bounds, z ∈ (ch29LevelPartialHomeomorph a).source := by
  obtain ⟨p,hp,f,b,hb,ha,hq⟩ := ch29EveryOrbit_mem_vertexQuotientPatch v bounds hD hF
    (Quotient.mk (ch29KernelOrbitSetoid v bounds) z)
  have hz : z ∈ ch29NonzeroPhasePatch v bounds f :=
    (ch29NonzeroPhasePatch_quotientTopology v bounds f).1 ▸ hq
  let c : Ch29VertexChartData v bounds := ⟨p,hp,f,b,hb,ha⟩
  let t := (ch29LevelParamHomeomorph c ⟨z,hz⟩).2
  let a : Ch29LevelChartData v bounds := ⟨c, fun j ↦ -(t j)⟩
  refine ⟨a, ch29LevelPartialHomeomorph_mem a z hz (fun j h ↦ ?_)⟩
  have he : (t j : ℂ) = -(t j : ℂ) := congrArg Subtype.val h
  exact Circle.coe_ne_zero _ (by linear_combination he / 2)

/-- The literal zero level with its inherited topology has the vertex
product atlas refined by stereographic phase charts. -/
@[implicit_reducible] def ch29LevelChartedSpace
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ChartedSpace (Ch29LevelModel n d) (zeroLevel v bounds) where
  atlas := range ch29LevelPartialHomeomorph
  chartAt z := ch29LevelPartialHomeomorph (ch29LevelPartialHomeomorph_cover hD hF z).choose
  mem_chart_source z := (ch29LevelPartialHomeomorph_cover hD hF z).choose_spec
  chart_mem_atlas z := ⟨(ch29LevelPartialHomeomorph_cover hD hF z).choose,rfl⟩

#print axioms ch29LevelComplementEquiv
#print axioms ch29LevelPartialHomeomorph_cover
#print axioms ch29LevelChartedSpace
end CannasHarness.Delzant
