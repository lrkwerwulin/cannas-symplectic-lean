import CannasHarness.CodexAIGCUnnumbered29LevelAtlas
import CannasHarness.CodexAIGCUnnumbered29LevelProductOverlap

/-! # Smooth structure on the literal Delzant zero level
Cannas da Silva, physical PDF 189:b006. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
namespace CannasHarness.Delzant
open Set Topology ChartedSpace
open scoped ContDiff Manifold InnerProductSpace
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

private def stereoLinear (p : Circle) :
    (ℝ ∙ (p : ℂ))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 1 (ne_zero_of_mem_unit_sphere p)).repr

private def circleRead (p : Circle) (z : ℂ) : EuclideanSpace ℝ (Fin 1) :=
  stereoLinear p (stereoToFun (p : ℂ) z)

private theorem circleRead_smoothAt (p t : Circle) (h : t ≠ p) :
    ContDiffAt ℝ ∞ (circleRead p) (t : ℂ) := by
  have ht : innerSL ℝ (p : ℂ) (t : ℂ) ≠ (1 : ℝ) := fun he ↦
    h ((sphere_ext_iff p t).mpr he).symm
  have ho : IsOpen {z : ℂ | innerSL ℝ (p : ℂ) z ≠ (1 : ℝ)} :=
    isOpen_ne_fun (innerSL ℝ (p : ℂ)).continuous continuous_const
  have hs := (contDiffOn_stereoToFun (v := (p : ℂ)) (n := ∞) (t : ℂ) ht).contDiffAt
    (ho.mem_nhds ht)
  exact (stereoLinear p).contDiff.contDiffAt.comp _ hs

private theorem circleRead_eq (p t : Circle) :
    circleRead p (t : ℂ) = stereographic' 1 p t := rfl

private theorem circleWrite_smooth (p : Circle) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((stereographic' 1 p).symm x : ℂ)) := by
  exact (contDiff_stereoInvFunAux (v := (p : ℂ))).comp
    (((ℝ ∙ (p : ℂ))ᗮ.subtypeL.contDiff).comp (stereoLinear p).symm.contDiff)

variable (a : Ch29LevelChartData v bounds)
local notation "C" => a.vertex
local notation "U" => ch29NonzeroPhasePatch v bounds (C).face
local notation "W" => ch29SliceCoordinateDomain v bounds (C).face (C).basis (C).basis_spec
local notation "P" => ch29LevelPartialHomeomorph a
local notation "J" => {j : Fin d // j ∉ Set.range (C).face}
local notation "e" => ch29LevelComplementEquiv (C).face

private def ambientWrite (x : Ch29LevelModel n d) : Fin d → ℂ :=
  ch29VertexLevelProductAmbientFill v bounds (C).face (C).basis (C).basis_spec
    (x.1, fun j : J ↦ ((stereographic' 1 (a.pole (e j))).symm (x.2 (e j)) : ℂ))

private theorem ambientWrite_smoothAt (x : Ch29LevelModel n d) (hx : x.1 ∈ W) :
    ContDiffAt ℝ ∞ (ambientWrite a) x := by
  let r (x : Ch29LevelModel n d) : (Fin n → ℂ) × (J → ℂ) :=
    (x.1, fun j : J ↦ ((stereographic' 1 (a.pole (e j))).symm (x.2 (e j)) : ℂ))
  have hr : ContDiff ℝ ∞ r := by
    apply ContDiff.prodMk contDiff_fst
    apply contDiff_pi.mpr
    intro j
    exact (circleWrite_smooth (a.pole (e j))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (e j) : (Fin (d-n) → EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1)).contDiff.comp contDiff_snd)
  have hm : r x ∈ ch29VertexLevelProductAmbientDomain v bounds (C).face (C).basis (C).basis_spec :=
    ⟨hx, fun _ ↦ Circle.coe_ne_zero _⟩
  exact ((ch29VertexLevelProductAmbientFill_smooth v bounds (C).face (C).basis (C).basis_spec _ hm).contDiffAt
    ((ch29VertexLevelProductAmbientDomain_isOpen v bounds (C).face (C).basis (C).basis_spec).mem_nhds hm)).comp x hr.contDiffAt

private def ambientRead (z : Fin d → ℂ) : Ch29LevelModel n d :=
  let r := ch29VertexLevelProductAmbientCoords v (C).face (C).basis z
  (r.1, fun j ↦ circleRead (a.pole j) (r.2 ((e).symm j)))

private theorem source_phases (z : zeroLevel v bounds) (hz : z ∈ (P).source) :
    ∃ _ : z ∈ U, ∀ j, ∃ t : Circle, t ≠ a.pole j ∧
      (ch29VertexLevelProductAmbientCoords v (C).face (C).basis z.1).2 ((e).symm j) = (t : ℂ) := by
  have hz' := hz
  unfold ch29LevelPartialHomeomorph at hz'
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at hz'
  have htar : z ∈ (ch29LevelSrcInclusion C).target := hz'.1.1
  have hU : z ∈ U := by
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at htar
    exact htar
  refine ⟨hU, fun j ↦ ?_⟩
  have hsub : (ch29LevelSrcInclusion C).symm z = ⟨z,hU⟩ := by
    apply Subtype.ext
    exact (ch29LevelSrcInclusion C).right_inv htar
  have hs : (ch29LevelParamHomeomorph C ⟨z,hU⟩).2 ∈ (ch29LevelPhaseChart a.pole).source := by
    have h := hz'.2
    rw [mem_preimage, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply, hsub,
      OpenPartialHomeomorph.prod_source] at h
    exact h.2
  let t := (ch29LevelParamHomeomorph C ⟨z,hU⟩).2 j
  refine ⟨t, (ch29LevelPhaseChart_source _ _).mp hs j, ?_⟩
  have heq := ch29VertexLevelProductAmbientCoords_eq v bounds (C).face (C).basis (C).basis_spec ⟨z,hU⟩
  change (ch29VertexLevelProductAmbientCoords v (C).face (C).basis z.1).2 ((e).symm j) =
    (t : ℂ)
  rw [heq]
  let u := (ch29VertexLevelProductHomeomorph v bounds (C).face (C).basis (C).basis_spec ⟨z,hU⟩).2
  have h := Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) e u ((e).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Subtype.val h.symm

private theorem ambientRead_smoothAt (z : zeroLevel v bounds) (hz : z ∈ (P).source) :
    ContDiffAt ℝ ∞ (ambientRead a) z.1 := by
  obtain ⟨hU,hp⟩ := source_phases a z hz
  let R := ch29VertexLevelProductAmbientCoords v (C).face (C).basis
  have hs : ContDiffAt ℝ ∞ R z.1 :=
    (ch29VertexLevelProductAmbientCoords_smooth v (C).face (C).basis z.1 hU).contDiffAt
      ((ch29OmittedNonzero_isOpen (C).face).mem_nhds hU)
  apply ContDiffAt.prodMk hs.fst
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨t,ht,he⟩ := hp j
  have hread : ContDiffAt ℝ ∞ (circleRead (a.pole j)) ((R z.1).2 ((e).symm j)) :=
    he ▸ circleRead_smoothAt (a.pole j) t ht
  change ContDiffAt ℝ ∞ (fun x ↦ circleRead (a.pole j) ((R x).2 ((e).symm j))) z.1
  have hcoord : ContDiffAt ℝ ∞ (fun x ↦ (R x).2 ((e).symm j)) z.1 :=
    (ContinuousLinearMap.proj (R := ℝ) ((e).symm j) : (J → ℂ) →L[ℝ] ℂ).contDiff.contDiffAt.comp _ hs.snd
  have hc := hread.comp z.1 hcoord
  exact hc


private theorem target_retained (x : Ch29LevelModel n d) (hx : x ∈ (P).target) : x.1 ∈ W := by
  unfold ch29LevelPartialHomeomorph at hx
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target] at hx
  have h := hx.1.1
  rw [ch29LevelRetainedInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at h
  exact h

private theorem ambientWrite_eq (x : Ch29LevelModel n d) (hx : x ∈ (P).target) :
    ambientWrite a x = ((P).symm x).1 := by
  have hw := target_retained a x hx
  let t (j : Fin (d - n)) := (stereographic' 1 (a.pole j)).symm (x.2 j)
  have he : (ch29LevelRetainedInclusion C).symm x.1 = ⟨x.1,hw⟩ := by
    apply Subtype.ext
    apply (ch29LevelRetainedInclusion C).right_inv
    rw [ch29LevelRetainedInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hw
  have hp : (ch29LevelPhaseChart a.pole).symm x.2 = t := rfl
  conv_rhs =>
    rw [ch29LevelPartialHomeomorph]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_symm_apply,

    OpenPartialHomeomorph.symm_symm, he, hp]
  exact ch29VertexLevelProductAmbientFill_eq v bounds (C).face (C).basis (C).basis_spec
    (⟨x.1,hw⟩, fun j ↦ t (e j))

private theorem ambientRead_eq (z : zeroLevel v bounds) (hz : z ∈ (P).source) :
    ambientRead a z.1 = P z := by
  obtain ⟨hU,_⟩ := source_phases a z hz
  have htar : z ∈ (ch29LevelSrcInclusion C).target := by
    rw [ch29LevelSrcInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hU
  have hsub : (ch29LevelSrcInclusion C).symm z = ⟨z,hU⟩ := by
    apply Subtype.ext
    exact (ch29LevelSrcInclusion C).right_inv htar
  rw [ch29LevelPartialHomeomorph, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply, hsub,
    OpenPartialHomeomorph.prod_apply]
  unfold ambientRead
  rw [ch29VertexLevelProductAmbientCoords_eq v bounds (C).face (C).basis (C).basis_spec ⟨z,hU⟩]
  apply Prod.ext
  · rfl
  · funext j
    let u := (ch29VertexLevelProductHomeomorph v bounds (C).face (C).basis (C).basis_spec ⟨z,hU⟩).2
    change circleRead (a.pole j) (u ((e).symm j) : ℂ) =
      stereographic' 1 (a.pole j) ((ch29LevelParamHomeomorph C ⟨z,hU⟩).2 j)
    rw [circleRead_eq]
    congr 1
    exact (show Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) e u j = u ((e).symm j) from by
      have h := Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) e u ((e).symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h).symm

/-- Smooth chart overlaps for the actual level, in the fixed real model. -/
theorem ch29LevelPartialTransitions_smooth (a' : Ch29LevelChartData v bounds) :
    ContDiffOn ℝ ∞ ((P).symm.trans (ch29LevelPartialHomeomorph a'))
      (((P).symm.trans (ch29LevelPartialHomeomorph a')).source) := by
  let s := ((P).symm.trans (ch29LevelPartialHomeomorph a')).source
  have hmem (x : Ch29LevelModel n d) (hx : x ∈ s) :
      x ∈ (P).target ∧ (P).symm x ∈ (ch29LevelPartialHomeomorph a').source := by
    simpa only [s, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] using hx
  have h : ContDiffOn ℝ ∞ (ambientRead a' ∘ ambientWrite a) s := by
    intro x hx
    have h₁ := ambientWrite_smoothAt a x (target_retained a x (hmem x hx).1)
    have h₂ := ambientRead_smoothAt a' ((P).symm x) (hmem x hx).2
    rw [← ambientWrite_eq a x (hmem x hx).1] at h₂
    exact (h₂.comp x h₁).contDiffWithinAt
  apply h.congr
  intro x hx
  rw [OpenPartialHomeomorph.trans_apply, Function.comp_apply, ambientWrite_eq a x (hmem x hx).1,
    ambientRead_eq a' _ (hmem x hx).2]

/-- The actual Delzant level, with its inherited topology, is a real smooth
manifold for the stereographic refinement of the vertex product charts. -/
theorem ch29LevelIsManifold
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    IsManifold 𝓘(ℝ,Ch29LevelModel n d) ∞ (zeroLevel v bounds) := by
  letI := ch29LevelChartedSpace hD hF
  apply isManifold_of_contDiffOn
  intro f g hf hg
  obtain ⟨c,rfl⟩ := hf
  obtain ⟨e',rfl⟩ := hg
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using
    ch29LevelPartialTransitions_smooth c e'

#print axioms ch29LevelPartialTransitions_smooth
#print axioms ch29LevelIsManifold


/-- Smoothness of the actual inclusion of the level in the ambient complex
vector space, in the same level atlas. -/
theorem ch29LevelInclusion_contMDiff
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29LevelChartedSpace hD hF
    ContMDiff 𝓘(ℝ,Ch29LevelModel n d) 𝓘(ℝ,Fin d → ℂ) ∞ (fun z : zeroLevel v bounds ↦ z.1) := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  intro z
  obtain ⟨a', ha⟩ := ch29LevelPartialHomeomorph_cover hD hF z
  let p := ch29LevelPartialHomeomorph a'
  have hp : p ∈ atlas (Ch29LevelModel n d) (zeroLevel v bounds) := ⟨a',rfl⟩
  have hread : ContMDiffAt 𝓘(ℝ,Ch29LevelModel n d) 𝓘(ℝ,Ch29LevelModel n d) ∞ p z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hp) ha
  have ht : p z ∈ p.target := p.map_source ha
  have hw := target_retained a' (p z) ht
  have hh := ((ambientWrite_smoothAt a' (p z) hw).contMDiffAt).comp z hread
  apply hh.congr_of_eventuallyEq
  filter_upwards [p.open_source.mem_nhds ha] with y hy
  change y.1 = ambientWrite a' (p y)
  rw [ambientWrite_eq a' (p y) (p.map_source hy), p.left_inv hy]

#print axioms ch29LevelInclusion_contMDiff

end CannasHarness.Delzant
