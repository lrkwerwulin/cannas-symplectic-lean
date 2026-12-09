import CannasHarness.CodexAIGCUnnumbered29LevelProjection
import CannasHarness.CodexAIGCUnnumbered29LevelEquivariance

/-! # The genuine vertex trivialization of the Delzant projection
Cannas da Silva, physical PDF 189:b008. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section
namespace CannasHarness.Delzant
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Z" => zeroLevel v bounds
local notation "Q" => ch29KernelOrbitQuotient v bounds
local notation "T" => (Fin (d-n) → Circle)
local notation "Mₜ" => ch29TorusModel (d-n)
local notation "X" => Ch29LevelModel n d
local notation "Ym" => (Fin n → ℂ)
local notation "IZ" => 𝓘(ℝ,X)
local notation "IQ" => 𝓘(ℝ,Ym)
local notation "IT" => 𝓘(ℝ,Mₜ)
local notation "q" => Quotient.mk (ch29KernelOrbitSetoid v bounds)
variable (c : Ch29VertexChartData v bounds)
local notation "U" => ch29NonzeroPhasePatch v bounds c.face
local notation "V" => ch29VertexQuotientPatch v bounds c.face
local notation "B" => ch29VertexPartialHomeomorph c

/-- The actual patch over the actual quotient, not a replacement base. -/
def ch29LevelOverQuotientHomeomorph : U ≃ₜ V × T :=
  (ch29LevelParamHomeomorph c).trans
    (((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm).prodCongr
      (Homeomorph.refl T))

/-- The vertex product, as a partial homeomorphism with actual open source
in the level and actual open target in the quotient times the real torus. -/
def ch29LevelTrivialization : OpenPartialHomeomorph Z (Q × T) :=
  ((ch29LevelSrcInclusion c).symm.trans
    (ch29LevelOverQuotientHomeomorph c).toOpenPartialHomeomorph).trans
    ((ch29VertexSourceInclusion c).prod (OpenPartialHomeomorph.refl T))

theorem ch29LevelTrivialization_source : (ch29LevelTrivialization c).source = U := by
  have hs : ((ch29VertexSourceInclusion c).prod (OpenPartialHomeomorph.refl T)).source =
      (univ : Set (V × T)) := by
    rw [OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source]
    have h : (ch29VertexSourceInclusion c).source = univ :=
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source ..
    rw [h, univ_prod_univ]
    rfl
  unfold ch29LevelTrivialization
  rw [OpenPartialHomeomorph.trans_source, hs]
  erw [preimage_univ, inter_univ]
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source]
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target ..

theorem ch29LevelTrivialization_target : (ch29LevelTrivialization c).target = V ×ˢ (univ : Set T) := by
  have hs : (ch29LevelSrcInclusion c).source = univ :=
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source ..
  unfold ch29LevelTrivialization
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, hs, preimage_univ, inter_univ,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
    OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target]
  have ht : (ch29VertexSourceInclusion c).target = V :=
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target ..
  rw [ht]

theorem ch29LevelTrivialization_apply (z : Z) (hz : z ∈ U) :
    ch29LevelTrivialization c z = (q z, (ch29LevelParamHomeomorph c ⟨z,hz⟩).2) := by
  have hs : (ch29LevelSrcInclusion c).symm z = ⟨z,hz⟩ := by
    apply Subtype.ext
    apply (ch29LevelSrcInclusion c).right_inv
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hz
  unfold ch29LevelTrivialization
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, hs,
    Homeomorph.toOpenPartialHomeomorph_apply]
  apply Prod.ext
  · let p := ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec
    have hp := ch29VertexLevelProduct_quotient_fst v bounds c.face c.basis c.basis_spec ⟨z,hz⟩
    change (p.symm ((ch29LevelParamHomeomorph c) ⟨z,hz⟩).1).1 = q z
    change p ⟨q z, ⟨z,hz,rfl⟩⟩ = ((ch29LevelParamHomeomorph c) ⟨z,hz⟩).1 at hp
    rw [← hp, p.symm_apply_apply]
  · rfl

/-- The level and product charts have identical coordinates wherever their
phase chart is defined. -/
theorem ch29LevelTrivialization_chart
    (pole : T) (z : Z) (hz : z ∈ U)
    (ht : (ch29LevelParamHomeomorph c ⟨z,hz⟩).2 ∈ (ch29LevelPhaseChart pole).source) :
    z ∈ (ch29LevelPartialHomeomorph ⟨c,pole⟩).source ∧
    (ch29LevelTrivialization c z).1 ∈ (B).source ∧
    (ch29LevelTrivialization c z).2 ∈ (ch29LevelPhaseChart pole).source ∧
    ch29LevelPartialHomeomorph ⟨c,pole⟩ z =
      (B (ch29LevelTrivialization c z).1, ch29LevelPhaseChart pole (ch29LevelTrivialization c z).2) := by
  have hs := ch29LevelPartialHomeomorph_mem ⟨c,pole⟩ z hz
    ((ch29LevelPhaseChart_source pole _).mp ht)
  obtain ⟨hq,he⟩ := ch29LevelProjection_chart_fst ⟨c,pole⟩ z hs
  rw [ch29LevelTrivialization_apply c z hz]
  refine ⟨hs,hq,ht, Prod.ext he.symm ?_⟩
  have hsub : (ch29LevelSrcInclusion c).symm z = ⟨z,hz⟩ := by
    apply Subtype.ext
    apply (ch29LevelSrcInclusion c).right_inv
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hz
  unfold ch29LevelPartialHomeomorph
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.prod_apply, hsub]

#print axioms ch29LevelTrivialization_source
#print axioms ch29LevelTrivialization_target
#print axioms ch29LevelTrivialization_apply
#print axioms ch29LevelTrivialization_chart

private theorem phaseChart_mem_atlas (pole : T) :
    letI := ch29TorusChartedSpace (d-n)
    ch29LevelPhaseChart pole ∈ atlas Mₜ T := by
  letI := ch29TorusChartedSpace (d-n)
  letI := finrank_real_complex_fact'
  change ∃ a : Fin (d-n) → OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)),
    a ∈ _ ∧ OpenPartialHomeomorph.pi a = ch29LevelPhaseChart pole
  refine ⟨fun j ↦ stereographic' 1 (pole j), ?_, rfl⟩
  intro i _
  exact ⟨pole i,rfl⟩

private theorem phaseChart_cover (t : T) :
    ∃ pole : T, t ∈ (ch29LevelPhaseChart pole).source := by
  refine ⟨fun j ↦ -(t j), (ch29LevelPhaseChart_source _ _).mpr (fun j h ↦ ?_)⟩
  have he : (t j : ℂ) = -(t j : ℂ) := congrArg Subtype.val h
  exact Circle.coe_ne_zero _ (by linear_combination he / 2)

private theorem get_matching_chart (pole : T) (z : Z)
    (hz : z ∈ (ch29LevelTrivialization c).source)
    (ht : (ch29LevelTrivialization c z).2 ∈ (ch29LevelPhaseChart pole).source) :
    z ∈ (ch29LevelPartialHomeomorph ⟨c,pole⟩).source ∧
    (ch29LevelTrivialization c z).1 ∈ (B).source ∧
    ch29LevelPartialHomeomorph ⟨c,pole⟩ z =
      (B (ch29LevelTrivialization c z).1, ch29LevelPhaseChart pole (ch29LevelTrivialization c z).2) := by
  have hz' : z ∈ U := ch29LevelTrivialization_source c ▸ hz
  rw [ch29LevelTrivialization_apply c z hz'] at ht
  obtain ⟨h1,h2,_,h4⟩ := ch29LevelTrivialization_chart c pole z hz' ht
  exact ⟨h1,h2,h4⟩

/-- The genuine vertex product is smooth over its entire open source. -/
theorem ch29LevelTrivialization_contMDiffOn
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    letI := ch29TorusChartedSpace (d-n)
    ContMDiffOn IZ ((IQ).prod IT) ∞ (ch29LevelTrivialization c) (ch29LevelTrivialization c).source := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29TorusChartedSpace (d-n)
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  letI := ch29TorusIsManifold (d-n)
  let R := ch29LevelTrivialization c
  intro z hz
  obtain ⟨pole,hphase⟩ := phaseChart_cover (R z).2
  let p := ch29LevelPartialHomeomorph ⟨c,pole⟩
  let t := ch29LevelPhaseChart pole
  have hpA : p ∈ IsManifold.maximalAtlas IZ ∞ Z := IsManifold.subset_maximalAtlas ⟨⟨c,pole⟩,rfl⟩
  have hbA : B ∈ IsManifold.maximalAtlas IQ ∞ Q := IsManifold.subset_maximalAtlas ⟨c,rfl⟩
  have htA : t ∈ IsManifold.maximalAtlas IT ∞ T := IsManifold.subset_maximalAtlas (phaseChart_mem_atlas pole)
  obtain ⟨hp,hb,he⟩ := get_matching_chart c pole z hz hphase
  have hps : ContMDiffAt IZ IZ ∞ p z := contMDiffAt_of_mem_maximalAtlas hpA hp
  have hfst : ContMDiff IZ IQ ∞ (fun x : X ↦ x.1) := (contDiff_fst (𝕜 := ℝ)).contMDiff
  have hsnd : ContMDiff IZ IT ∞ (fun x : X ↦ x.2) := (contDiff_snd (𝕜 := ℝ)).contMDiff
  have hbT : (p z).1 ∈ (B).target := (congrArg Prod.fst he).symm ▸ (B).map_source hb
  have htT : (p z).2 ∈ t.target := (congrArg Prod.snd he).symm ▸ t.map_source hphase
  have H1 := (contMDiffAt_symm_of_mem_maximalAtlas hbA hbT).comp z ((hfst (p z)).comp z hps)
  have H2 := (contMDiffAt_symm_of_mem_maximalAtlas htA htT).comp z ((hsnd (p z)).comp z hps)
  apply ContMDiffAt.contMDiffWithinAt
  apply (H1.prodMk H2).congr_of_eventuallyEq
  have hR : ContinuousAt R z := R.continuousOn.continuousAt (R.open_source.mem_nhds hz)
  filter_upwards [R.open_source.mem_nhds hz, hR.snd (t.open_source.mem_nhds hphase)] with y hy hyt
  obtain ⟨_,hyq,hyE⟩ := get_matching_chart c pole y hy hyt
  change R y = ((B).symm (p y).1, t.symm (p y).2)
  rw [hyE, (B).left_inv hyq, t.left_inv hyt]

/-- The inverse product is smooth on the full product of the quotient patch
with the complementary torus. -/
theorem ch29LevelTrivialization_symm_contMDiffOn
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    letI := ch29TorusChartedSpace (d-n)
    ContMDiffOn ((IQ).prod IT) IZ ∞ (ch29LevelTrivialization c).symm (ch29LevelTrivialization c).target := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29TorusChartedSpace (d-n)
  letI := ch29LevelIsManifold hD hF
  letI := ch29VertexIsManifold hD hF
  letI := ch29TorusIsManifold (d-n)
  let R := ch29LevelTrivialization c
  intro y hy
  let z := R.symm y
  have hz : z ∈ R.source := R.map_target hy
  have hyz : R z = y := R.right_inv hy
  obtain ⟨pole,hphase⟩ := phaseChart_cover y.2
  let p := ch29LevelPartialHomeomorph ⟨c,pole⟩
  let t := ch29LevelPhaseChart pole
  have hpA : p ∈ IsManifold.maximalAtlas IZ ∞ Z := IsManifold.subset_maximalAtlas ⟨⟨c,pole⟩,rfl⟩
  have hbA : B ∈ IsManifold.maximalAtlas IQ ∞ Q := IsManifold.subset_maximalAtlas ⟨c,rfl⟩
  have htA : t ∈ IsManifold.maximalAtlas IT ∞ T := IsManifold.subset_maximalAtlas (phaseChart_mem_atlas pole)
  have hzp : (R z).2 ∈ t.source := hyz.symm ▸ hphase
  obtain ⟨hp,hb,he⟩ := get_matching_chart c pole z hz hzp
  rw [hyz] at hb he
  have h1 : ContMDiffAt ((IQ).prod IT) IQ ∞ (fun u : Q × T ↦ B u.1) y :=
    (contMDiffAt_of_mem_maximalAtlas hbA hb).comp y contMDiffAt_fst
  have h2 : ContMDiffAt ((IQ).prod IT) IT ∞ (fun u : Q × T ↦ t u.2) y :=
    (contMDiffAt_of_mem_maximalAtlas htA hphase).comp y contMDiffAt_snd
  have hw : (B y.1,t y.2) ∈ p.target := he ▸ p.map_source hp
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hpA hw).comp y (h1.prodMk_space h2)).congr_of_eventuallyEq
  filter_upwards [R.open_target.mem_nhds hy, continuous_snd.continuousAt (t.open_source.mem_nhds hphase)]
    with w hw hwt
  have hRw : R (R.symm w) = w := R.right_inv hw
  have hwt' : (R (R.symm w)).2 ∈ t.source := hRw.symm ▸ hwt
  obtain ⟨hpw,_,he'⟩ := get_matching_chart c pole (R.symm w) (R.map_target hw) hwt'
  change R.symm w = p.symm (B w.1, t w.2)
  rw [hRw] at he'
  rw [← he', p.left_inv hpw]

#print axioms ch29LevelTrivialization_contMDiffOn
#print axioms ch29LevelTrivialization_symm_contMDiffOn


/-- Exact equivariance of the smooth trivialization for the actual kernel,
written in inverse phase coordinates. -/
theorem ch29LevelTrivialization_equivariant
    (a : {a : Fin d → Circle // torusProjection v a = 1})
    (z : Z) (hz : z ∈ U) :
    let y := ch29DiagonalOnLevel v bounds a.1 z
    y ∈ (ch29LevelTrivialization c).source ∧
    ch29LevelTrivialization c y =
      ((ch29LevelTrivialization c z).1,
        fun i ↦ (a.1 ((ch29LevelComplementEquiv c.face).symm i).1)⁻¹ *
          (ch29LevelTrivialization c z).2 i) := by
  let u : U := ⟨z,hz⟩
  let y := ch29VertexLevelKernelAction v bounds c.face a u
  change y.1 ∈ (ch29LevelTrivialization c).source ∧
    ch29LevelTrivialization c y.1 =
      ((ch29LevelTrivialization c z).1,
        fun i ↦ (a.1 ((ch29LevelComplementEquiv c.face).symm i).1)⁻¹ *
          (ch29LevelTrivialization c z).2 i)
  refine ⟨?_, ?_⟩
  · rw [ch29LevelTrivialization_source c]
    exact y.2
  rw [ch29LevelTrivialization_apply c y.1 y.2, ch29LevelTrivialization_apply c z hz]
  apply Prod.ext
  · have hor : (ch29KernelOrbitSetoid v bounds).r z y.1 := ⟨a.1,a.2,rfl⟩
    exact (Quotient.sound hor).symm
  · funext i
    let e := ch29LevelComplementEquiv c.face
    let p := ch29VertexLevelProductHomeomorph v bounds c.face c.basis c.basis_spec
    let res := Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) e
    have he (t : {j : Fin d // j ∉ Set.range c.face} → Circle) :
        res t i = t (e.symm i) := by
      have H := Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) e t (e.symm i)
      rw [Equiv.apply_symm_apply] at H
      exact H
    change res (p y).2 i = (a.1 (e.symm i).1)⁻¹ * res (p u).2 i
    rw [he, he]
    exact congrArg (fun x ↦ x.2 (e.symm i))
      (ch29VertexLevelProduct_equivariance v bounds c.face c.basis c.basis_spec a u)

#print axioms ch29LevelTrivialization_equivariant

end CannasHarness.Delzant
