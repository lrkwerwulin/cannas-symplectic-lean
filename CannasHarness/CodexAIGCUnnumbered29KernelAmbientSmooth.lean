import CannasHarness.CodexAIGCUnnumbered29LevelProjection
import CannasHarness.CodexAIGCUnnumbered29LevelEquivariance

/-! # Smooth ambient action of the actual Delzant kernel
Cannas da Silva, physical PDF 189:b008. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace CannasHarness.Delzant
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold InnerProductSpace
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Z" => zeroLevel v bounds
local notation "T" => (Fin (d-n) → Circle)
local notation "IT" => 𝓘(ℝ,ch29TorusModel (d-n))
local notation "IZ" => 𝓘(ℝ,Ch29LevelModel n d)
local notation "IE" => 𝓘(ℝ,Fin d → ℂ)
variable (c : Ch29VertexChartData v bounds)

/-- A fixed vertex gives coordinates on the actual kernel by the accepted
complementary restriction homeomorphism. -/
def ch29KernelTorusParam : T ≃ₜ {a : Fin d → Circle // torusProjection v a = 1} :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) (ch29LevelComplementEquiv c.face)).symm.trans
    (ch29KernelComplementHomeomorph v c.face c.basis c.basis_spec).symm

private theorem phaseInput_eq (t : T) :
    ch29ExplicitGauge v c.face c.basis
      (ch29ConjugatePhaseInput c.face (fun j ↦ (t (ch29LevelComplementEquiv c.face j) : ℂ))) =
      (ch29KernelTorusParam c t).1 := by
  classical
  let e := ch29KernelComplementHomeomorph v c.face c.basis c.basis_spec
  let r := ch29LevelComplementEquiv c.face
  let z := ch29ConjugatePhaseInput c.face (fun j ↦ (t (r j) : ℂ))
  let u := ch29InputPhase c.face z
  obtain ⟨k,hk⟩ := ch29KernelMonomialLift_spec v c.face c.basis c.basis_spec u
  let a : {a : Fin d → Circle // torusProjection v a = 1} := ⟨ch29KernelMonomialLift v c.face c.basis u, k⟩
  suffices h : a = e.symm (fun j ↦ t (r j)) from congrArg Subtype.val h
  apply e.injective
  rw [e.apply_symm_apply]
  funext j
  change ch29KernelMonomialLift v c.face c.basis u j.1 = t (r j)
  rw [hk j j.2]
  have hz : z j.1 = ((t (r j))⁻¹ : Circle) := by
    rw [Circle.coe_inv_eq_conj]
    simp only [z, ch29ConjugatePhaseInput, dif_pos j.2]
  have hzn : z j.1 ≠ 0 := hz ▸ Circle.coe_ne_zero _
  apply Subtype.ext
  change (ch29InputPhase c.face z j.1 : ℂ) = (t (r j) : ℂ)
  unfold ch29InputPhase
  rw [dif_pos ⟨j.2,hzn⟩]
  change ((‖z j.1‖ : ℂ) / z j.1) = (t (r j) : ℂ)
  rw [hz, Circle.norm_coe, Complex.ofReal_one, Circle.coe_inv, one_div, inv_inv]

/-- The genuine kernel inclusion into ambient complex coordinates is
smooth in the real torus parametrization. -/
theorem ch29KernelTorusParam_contMDiff_toComplex :
    letI := ch29TorusChartedSpace (d-n)
    ContMDiff IT IE ∞ (fun t : T ↦ fun i ↦ ((ch29KernelTorusParam c t).1 i : ℂ)) := by
  classical
  letI := ch29TorusChartedSpace (d-n)
  let r := ch29LevelComplementEquiv c.face
  let s (t : T) := ch29ConjugatePhaseInput c.face (fun j ↦ (t (r j) : ℂ))
  have hs : ContMDiff IT IE ∞ s := by
    apply contMDiff_pi_space.mpr
    intro i
    by_cases hi : i ∉ Set.range c.face
    · have h : ContMDiff IT 𝓘(ℝ,ℂ) ∞ (fun t : T ↦ (t (r ⟨i,hi⟩) : ℂ)) :=
        ch29Circle_contMDiff_coe.comp (ch29FiniteProduct_contMDiff_eval (r ⟨i,hi⟩))
      have hc : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Complex.conjCLE : ℂ → ℂ) :=
        Complex.conjCLE.contDiff.contMDiff
      simpa only [s, ch29ConjugatePhaseInput, dif_pos hi, Function.comp_def, Complex.conjCLE_apply] using hc.comp h
    · simpa only [s, ch29ConjugatePhaseInput, dif_neg hi] using
        (contMDiff_const : ContMDiff IT 𝓘(ℝ,ℂ) ∞ (fun _ : T ↦ (1 : ℂ)))
  have hne (t : T) : s t ∈ ch29OmittedNonzero c.face := by
    intro i hi
    simpa only [s, ch29ConjugatePhaseInput, dif_pos hi, map_ne_zero] using Circle.coe_ne_zero (t (r ⟨i,hi⟩))
  intro t
  have h := ((ch29ExplicitGauge_smooth v c.face c.basis (s t) (hne t)).contDiffAt
    ((ch29OmittedNonzero_isOpen c.face).mem_nhds (hne t))).contMDiffAt.comp t (hs t)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun u ↦ by
    change (fun i ↦ ((ch29KernelTorusParam c u).1 i : ℂ)) =
      fun i ↦ (ch29ExplicitGauge v c.face c.basis (s u) i : ℂ)
    rw [phaseInput_eq c u])

/-- The genuine diagonal kernel action on the literal level, via the actual
kernel coordinates attached to a fixed vertex. -/
def ch29KernelActionParam (tz : T × Z) : Z :=
  ch29DiagonalOnLevel v bounds (ch29KernelTorusParam c tz.1).1 tz.2

/-- The diagonal action followed by inclusion into complex space is jointly smooth. -/
theorem ch29KernelActionParam_contMDiff_toComplex
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29TorusChartedSpace (d-n)
    letI := ch29LevelChartedSpace hD hF
    ContMDiff ((IT).prod IZ) IE ∞ (fun tz : T × Z ↦ (ch29KernelActionParam c tz).1) := by
  letI := ch29TorusChartedSpace (d-n)
  letI := ch29LevelChartedSpace hD hF
  have hp₁ : ContMDiff ((IT).prod IZ) IT ∞ (@Prod.fst T Z) := contMDiff_fst
  have hp₂ : ContMDiff ((IT).prod IZ) IZ ∞ (@Prod.snd T Z) := contMDiff_snd
  have hk := (ch29KernelTorusParam_contMDiff_toComplex c).comp hp₁
  have hz := (ch29LevelInclusion_contMDiff hD hF).comp hp₂
  apply contMDiff_pi_space.mpr
  intro i
  have hm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ →L[ℝ] ℂ) ∞ (ContinuousLinearMap.mul ℝ ℂ : ℂ → ℂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff
  exact (hm.comp (contMDiff_pi_space.mp hk i)).clm_apply (contMDiff_pi_space.mp hz i)

#print axioms ch29KernelTorusParam_contMDiff_toComplex
#print axioms ch29KernelActionParam_contMDiff_toComplex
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

section AmbientRead
variable (a : Ch29LevelChartData v bounds)
local notation "C" => a.vertex
local notation "U" => ch29NonzeroPhasePatch v bounds (C).face
local notation "W" => ch29SliceCoordinateDomain v bounds (C).face (C).basis (C).basis_spec
local notation "P" => ch29LevelPartialHomeomorph a
local notation "J" => {j : Fin d // j ∉ Set.range (C).face}
local notation "e" => ch29LevelComplementEquiv (C).face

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


end AmbientRead

section RestrictionCriterion
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (IM : ModelWithCorners ℝ E H)

/-- The actual level atlas detects smoothness on its ambient inclusion.
This is proved using the stereographic coordinate formulas, not assumed as
a submanifold property. -/
theorem ch29Level_contMDiff_of_coe
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (f : M → Z) (hf : ContMDiff IM IE ∞ (fun x ↦ (f x).1)) :
    letI := ch29LevelChartedSpace hD hF
    ContMDiff IM IZ ∞ f := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29LevelIsManifold hD hF
  have hc : Continuous f := continuous_induced_rng.2 hf.continuous
  intro x
  obtain ⟨a,ha⟩ := ch29LevelPartialHomeomorph_cover hD hF (f x)
  let p := ch29LevelPartialHomeomorph a
  have hpa : p ∈ IsManifold.maximalAtlas IZ ∞ Z :=
    IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  have hR := (ambientRead_smoothAt a (f x) ha).contMDiffAt.comp x (hf x)
  have heq := ambientRead_eq a (f x) ha
  have hp : ContMDiffAt IZ IZ ∞ p.symm (p (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hpa (p.map_source ha)
  rw [← heq] at hp
  apply (hp.comp x hR).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (p.open_source.mem_nhds ha)] with y hy
  change f y = p.symm (ambientRead a (f y).1)
  rw [ambientRead_eq a (f y) hy, p.left_inv hy]

end RestrictionCriterion

/-- Joint smoothness of the actual diagonal kernel action as a map into
the actual Delzant level, in its verified atlas. -/
theorem ch29KernelActionParam_contMDiff
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29TorusChartedSpace (d-n)
    letI := ch29LevelChartedSpace hD hF
    ContMDiff ((IT).prod IZ) IZ ∞ (ch29KernelActionParam c) := by
  letI := ch29TorusChartedSpace (d-n)
  letI := ch29LevelChartedSpace hD hF
  exact ch29Level_contMDiff_of_coe ((IT).prod IZ) hD hF _
    (ch29KernelActionParam_contMDiff_toComplex c hD hF)

#print axioms ch29Level_contMDiff_of_coe
#print axioms ch29KernelActionParam_contMDiff

end CannasHarness.Delzant
