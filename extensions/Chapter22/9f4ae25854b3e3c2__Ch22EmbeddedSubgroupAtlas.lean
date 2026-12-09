import CannasHarness.Ch23CompactOrbitCoset

/-! Native charts for an actual subgroup of a real Lie group from one
exact smooth relative chart on an ambient neighborhood of the identity.
Translations are ambient Lie-group translations; no pre-existing
manifold or Lie structure on the subgroup, and no compactness assumption.
This is the atlas component for Cannas HW17(3). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Topology ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22EmbeddedSubgroupAtlas
open Ch23CompactOrbitLocalPatch Ch23CompactOrbitAtlas Ch23CompactOrbitCoset

variable {D K G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The actual full subgroup intersection, rather than just a smooth
parametrization taking values somewhere in the subgroup. -/
structure UnitSubgroupPatch (H : Subgroup G) where
  ambient : Set G
  parameters : Set K
  sectionMap : K → G
  readout : G → K
  ambient_open : IsOpen ambient
  unit_mem : (1 : G) ∈ ambient
  parameters_open : IsOpen parameters
  zero_mem : (0 : K) ∈ parameters
  section_zero : sectionMap 0 = 1
  readout_one : readout 1 = 0
  section_smooth : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ sectionMap parameters
  readout_smooth : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ readout ambient
  inverse_on : ∀ u ∈ parameters, readout (sectionMap u) = u
  image_exact : sectionMap '' parameters = (H : Set G) ∩ ambient

local instance leftSubgroupAction (H : Subgroup G) : MulAction H G :=
  MulAction.compHom G H.subtype

omit [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem subgroup_orbit_eq (H : Subgroup G) (h : H) :
    MulAction.orbit H (h : G) = (H : Set G) := by
  ext g
  change g ∈ MulAction.orbit H (h : G) ↔ g ∈ H
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a,ha⟩
    change (a : G) * (h : G) = g at ha
    rw [← ha]
    exact H.mul_mem a.property h.property
  · intro hg
    refine ⟨⟨g * (h : G)⁻¹,H.mul_mem hg (H.inv_mem h.property)⟩,?_⟩
    change (g * (h : G)⁻¹) * (h : G) = g
    rw [inv_mul_cancel_right]

/-- Translate the actual unit chart to another subgroup point through
the true ambient left translation diffeomorphism. -/
def translatedPatch (H : Subgroup G) (P : UnitSubgroupPatch (D := D) (K := K) H) (h : H) :
    OrbitGraphPatch (E := D) (G := H) K (h : G) := by
  let F : G → G := fun g => (h : G) * g
  let B : G → G := fun g => (h : G)⁻¹ * g
  have hF : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ F := contMDiff_const.mul contMDiff_id
  have hB : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ B := contMDiff_const.mul contMDiff_id
  have hB₀ : B (h : G) = 1 := inv_mul_cancel _
  have hF₀ : F 1 = (h : G) := mul_one _
  have hBF (x : G) : B (F x) = x := inv_mul_cancel_left _ _
  have hFB (x : G) : F (B x) = x := mul_inv_cancel_left _ _
  refine { ambient := B ⁻¹' P.ambient
           params := P.parameters
           sectionMap := F ∘ P.sectionMap
           readout := P.readout ∘ B
           ambient_open := P.ambient_open.preimage hB.continuous
           ambient_center := ?_
           params_open := P.parameters_open
           center_param := ?_
           center_section := ?_
           section_smooth := hF.comp_contMDiffOn P.section_smooth
           readout_smooth := P.readout_smooth.comp hB.contMDiffOn (fun _ hx => hx)
           readout_section := ?_
           section_image := ?_ }
  · change B (h : G) ∈ P.ambient
    rw [hB₀]
    exact P.unit_mem
  · change P.readout (B (h : G)) ∈ P.parameters
    rw [hB₀,P.readout_one]
    exact P.zero_mem
  · change F (P.sectionMap (P.readout (B (h : G)))) = h.val
    rw [hB₀,P.readout_one,P.section_zero,hF₀]
  · intro u hu
    change P.readout (B (F (P.sectionMap u))) = u
    rw [hBF]
    exact P.inverse_on u hu
  · rw [subgroup_orbit_eq H h]
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hx : P.sectionMap u ∈ P.sectionMap '' P.parameters := ⟨u,hu,rfl⟩
      rw [P.image_exact] at hx
      refine ⟨H.mul_mem h.property hx.1,?_⟩
      change B (F (P.sectionMap u)) ∈ P.ambient
      rw [hBF]
      exact hx.2
    · rintro ⟨hx,hxa⟩
      have hmem : B x ∈ (H : Set G) ∩ P.ambient :=
        ⟨H.mul_mem (H.inv_mem h.property) hx,hxa⟩
      rw [← P.image_exact] at hmem
      obtain ⟨u,hu,he⟩ := hmem
      exact ⟨u,hu,(congrArg F he).trans (hFB x)⟩

omit [TopologicalSpace G] in
private theorem orbit_one_eq (H : Subgroup G) :
    MulAction.orbit H (1 : G) = (H : Set G) :=
  subgroup_orbit_eq H (1 : H)

/-- The actual H orbit of the unit of G has the actual subgroup topology. -/
def subgroupOrbitHomeo (H : Subgroup G) : H ≃ₜ MulAction.orbit H (1 : G) :=
  Homeomorph.setCongr (orbit_one_eq H).symm

private def nativeFamily (H : Subgroup G) (P : UnitSubgroupPatch (D := D) (K := K) H)
    (q : MulAction.orbit H (1 : G)) : OrbitChart (E := D) (R := K) (1 : G) q :=
  let h := (subgroupOrbitHomeo H).symm q
  orbitChartOfGraph q (translatedPatch H P h)

/-- A genuine atlas on the original subgroup subtype. -/
@[implicit_reducible] def subgroupAtlas (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) : ChartedSpace K H :=
  letI : ChartedSpace K (MulAction.orbit H (1 : G)) := orbit_atlas (nativeFamily H P)
  pulledAtlas (R := K) (subgroupOrbitHomeo H)

theorem subgroupAtlas_manifold (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) :
    letI : ChartedSpace K H := subgroupAtlas H P
    IsManifold 𝓘(ℝ,K) ∞ H := by
  letI : ChartedSpace K (MulAction.orbit H (1 : G)) := orbit_atlas (nativeFamily H P)
  letI : IsManifold 𝓘(ℝ,K) ∞ (MulAction.orbit H (1 : G)) := orbit_atlas_manifold (nativeFamily H P)
  exact pulled_manifold (R := K) (subgroupOrbitHomeo H)

theorem subgroup_inclusion_smooth (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) :
    letI : ChartedSpace K H := subgroupAtlas H P
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ (Subtype.val : H → G) := by
  letI : ChartedSpace K (MulAction.orbit H (1 : G)) := orbit_atlas (nativeFamily H P)
  letI : IsManifold 𝓘(ℝ,K) ∞ (MulAction.orbit H (1 : G)) := orbit_atlas_manifold (nativeFamily H P)
  letI : ChartedSpace K H := subgroupAtlas H P
  exact (orbit_inclusion_smooth (nativeFamily H P)).comp
    (pulled_forward_smooth (R := K) (subgroupOrbitHomeo H))

theorem subgroup_inclusion_derivative_injective (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) :
    letI : ChartedSpace K H := subgroupAtlas H P
    ∀ h : H, Injective (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (Subtype.val : H → G) h) := by
  let v := nativeFamily H P
  letI : ChartedSpace K (MulAction.orbit H (1 : G)) := orbit_atlas v
  letI : IsManifold 𝓘(ℝ,K) ∞ (MulAction.orbit H (1 : G)) := orbit_atlas_manifold v
  letI : ChartedSpace K H := subgroupAtlas H P
  letI : IsManifold 𝓘(ℝ,K) ∞ H := subgroupAtlas_manifold H P
  let d := pulledDiffeomorph (R := K) (subgroupOrbitHomeo H)
  intro h
  have hc := mfderiv_comp h
    ((orbit_inclusion_smooth v).mdifferentiableAt (x := d h) (by simp))
    (d.contMDiff_toFun.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (Subtype.val : H → G) h =
      (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
        (Subtype.val : MulAction.orbit H (1 : G) → G) (d h)).comp
        (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) d h) at hc
  rw [hc]
  exact (orbit_inclusion_derivative_injective v (d h)).comp
    (d.mfderivToContinuousLinearEquiv (by simp) h).injective

/-- Initial smoothness of the native atlas, via the actual ambient
readout in a chart. This is what transfers the group operations. -/
theorem smooth_into_subgroup_at {E F₀ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F₀] [TopologicalSpace N] [ChartedSpace F₀ N]
    {I : ModelWithCorners ℝ E F₀} (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) (f : N → H) (x : N)
    (hf : ContMDiffAt I 𝓘(ℝ,D) ∞ ((Subtype.val : H → G) ∘ f) x) :
    letI : ChartedSpace K H := subgroupAtlas H P
    ContMDiffAt I 𝓘(ℝ,K) ∞ f x := by
  let v := nativeFamily H P
  letI : ChartedSpace K (MulAction.orbit H (1 : G)) := orbit_atlas v
  letI : IsManifold 𝓘(ℝ,K) ∞ (MulAction.orbit H (1 : G)) := orbit_atlas_manifold v
  letI : ChartedSpace K H := subgroupAtlas H P
  let d := pulledDiffeomorph (R := K) (subgroupOrbitHomeo H)
  let F := d ∘ f
  let A := v (F x)
  have hF : ContinuousAt F x := IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  have hFx : F x ∈ A.chart.source := chart_contains_center v (F x)
  have hR := (A.patch.readout_smooth (F x).val A.patch.ambient_center).contMDiffAt
    (A.patch.ambient_open.mem_nhds A.patch.ambient_center)
  have hFA : ContMDiffAt I 𝓘(ℝ,K) ∞ (A.patch.readout ∘ Subtype.val ∘ F) x :=
    hR.comp x hf
  have hloc : ContMDiffAt I 𝓘(ℝ,K) ∞ F x := by
    apply contMDiffAt_iff_target.mpr
    refine ⟨hF,?_⟩
    apply hFA.congr_of_eventuallyEq
    filter_upwards [hF (A.chart.open_source.mem_nhds hFx)] with y hy
    change A.chart (F y) = A.patch.readout (F y).val
    exact A.read (F y) hy
  have hpair := d.contMDiff_invFun.contMDiffAt.comp x hloc
  exact hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => d.left_inv (f y)))

/-- Both original subgroup operations are genuine smooth maps on the
constructed atlas. No Lie group structure on H is an input. -/
theorem subgroupAtlas_lieGroup (H : Subgroup G)
    (P : UnitSubgroupPatch (D := D) (K := K) H) :
    letI : ChartedSpace K H := subgroupAtlas H P
    LieGroup 𝓘(ℝ,K) ∞ H := by
  letI : ChartedSpace K H := subgroupAtlas H P
  have hj := subgroup_inclusion_smooth H P
  refine { compatible := (subgroupAtlas_manifold H P).compatible
           contMDiff_mul := ?_
           contMDiff_inv := ?_ }
  · intro x
    apply smooth_into_subgroup_at H P (fun z : H × H => z.1 * z.2) x
    exact ((hj.comp contMDiff_fst).mul (hj.comp contMDiff_snd)).contMDiffAt
  · intro x
    apply smooth_into_subgroup_at H P (fun z : H => z⁻¹) x
    exact hj.inv.contMDiffAt

end CannasHarness.Smooth.Ch22EmbeddedSubgroupAtlas
