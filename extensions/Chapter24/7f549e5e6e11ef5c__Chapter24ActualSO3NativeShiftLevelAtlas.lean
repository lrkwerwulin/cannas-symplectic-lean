import CannasHarness.Chapter24ActualSO3NativeShiftGaugeLocalSmooth

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual shifted zero subtype with its genuine native regular-level atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftFree

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker
local instance levelRadiusModelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel r) := Prod.normedSpace
local instance levelNormalModelSpace (r : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel r a) := Prod.normedSpace

/-- A chart index consists of actual native source data from the
verified angular-radius chart and coadjoint cap, with a point of its true level. -/
structure ActualShiftLevelSliceSpec (A : NativeSO3CoadjointSpherePatch x hx) : Type where
  q : NativeCotangent
  hq : 0 < actualAngularRadiusSquare q
  radiusChart : ActualAngularRadiusRegularChart q hq
  g : G
  radius_eq : actualAngularRadiusSquare q = inner ℝ x x
  center : ActualShiftedZero x
  center_mem : center.val ∈ (actualNativeShiftedZeroChart A radiusChart g).source

variable {A : NativeSO3CoadjointSpherePatch x hx}

abbrev ActualShiftLevelSliceSpec.K (P : ActualShiftLevelSliceSpec A) := ActualAngularRadiusKernel P.q

abbrev ActualShiftLevelSliceSpec.normal (P : ActualShiftLevelSliceSpec A) :=
  actualNativeShiftedZeroChart A P.radiusChart P.g
abbrev ActualShiftLevelSliceSpec.window (P : ActualShiftLevelSliceSpec A) :=
  actualShiftedSliceWindow A P.radiusChart P.g
abbrev ActualShiftLevelSliceSpec.inc (P : ActualShiftLevelSliceSpec A) :=
  actualShiftedSliceInclusion A P.radiusChart P.g

/-- Center data genuinely exist at every point of the literal actual zero. -/
def actualShiftLevelSliceAt (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : ActualShiftLevelSliceSpec A :=
  let q := z.val.1
  let p := z.val.2
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p z.property
  let B := Classical.choice (actualAngularRadius_exists_regular_chart q hq)
  let hCenter := actualNativeShiftedZeroChart_center A B p z.property
  ⟨q,hq,B,actualOrbitRepresentative p,hCenter.2.2,z,hCenter.1⟩

theorem actualShiftLevelSliceAt_center (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : (actualShiftLevelSliceAt A z).center = z := rfl

private def actualShiftRawForward (P : ActualShiftLevelSliceSpec A) (z : ActualShiftedZero x) : P.K :=
  (P.normal z.val).1.2

private def actualShiftRawInverse (P : ActualShiftLevelSliceSpec A) (u : P.K) : ActualShiftedZero x := by
  classical
  exact if hu : u ∈ P.window then
    ⟨P.inc u,actualShiftedSliceInclusion_zero A P.radiusChart P.g P.radius_eq u hu⟩
  else P.center

private theorem actualShiftRawInverse_val (P : ActualShiftLevelSliceSpec A) (u : P.K) (hu : u ∈ P.window) :
    (actualShiftRawInverse P u).val = P.inc u := by
  simp only [actualShiftRawInverse,dif_pos hu]

private theorem actualShiftRawForward_zero_normals (P : ActualShiftLevelSliceSpec A)
    (z : ActualShiftedZero x) (hz : z.val ∈ P.normal.source) :
    P.normal z.val = actualShiftedSliceLinear P.q x (actualShiftRawForward P z) := by
  have he := (actualNativeShiftedZeroChart_zero_iff A P.radiusChart P.g P.radius_eq z.val hz).mp z.property
  change P.normal z.val = ((0,actualShiftRawForward P z),0)
  exact Prod.ext (Prod.ext he.1 rfl) he.2

private theorem actualShiftRawForward_mem_window (P : ActualShiftLevelSliceSpec A)
    (z : ActualShiftedZero x) (hz : z.val ∈ P.normal.source) :
    actualShiftRawForward P z ∈ P.window := by
  change actualShiftedSliceLinear P.q x (actualShiftRawForward P z) ∈ P.normal.target
  rw [← actualShiftRawForward_zero_normals P z hz]
  exact P.normal.map_source hz

/-- True smooth-level local coordinates before changing the linear model.
Their topology is the inherited original zero-subtype topology. -/
def actualShiftLevelRawChart (P : ActualShiftLevelSliceSpec A) : OpenPartialHomeomorph (ActualShiftedZero x) P.K where
  toPartialEquiv := {
    toFun := actualShiftRawForward P
    invFun := actualShiftRawInverse P
    source := Subtype.val ⁻¹' P.normal.source
    target := P.window
    map_source' := actualShiftRawForward_mem_window P
    map_target' := by
      intro u hu
      change (actualShiftRawInverse P u).val ∈ P.normal.source
      rw [actualShiftRawInverse_val P u hu]
      exact actualShiftedSliceInclusion_source A P.radiusChart P.g u hu
    left_inv' := by
      intro z hz
      apply Subtype.ext
      change (actualShiftRawInverse P (actualShiftRawForward P z)).val = z.val
      rw [actualShiftRawInverse_val P _ (actualShiftRawForward_mem_window P z hz)]
      change P.normal.symm (actualShiftedSliceLinear P.q x (actualShiftRawForward P z)) = z.val
      rw [← actualShiftRawForward_zero_normals P z hz]
      exact P.normal.left_inv hz
    right_inv' := by
      intro u hu
      change (P.normal (actualShiftRawInverse P u).val).1.2 = u
      rw [actualShiftRawInverse_val P u hu,actualShiftedSliceInclusion_chart A P.radiusChart P.g u hu]
      rfl }
  open_source := P.normal.open_source.preimage continuous_subtype_val
  open_target := actualShiftedSliceWindow_open A P.radiusChart P.g
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : ActualShiftedZero x => P.normal z.val)
        (Subtype.val ⁻¹' P.normal.source) :=
      P.normal.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
    exact h.fst.snd
  continuousOn_invFun := by
    letI := actualCoadjointRotatedChartedSpace A
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (actualShiftedSliceInclusion_smooth A P.radiusChart P.g).continuousOn.congr
      (actualShiftRawInverse_val P)

theorem actualShiftLevelRawChart_source (P : ActualShiftLevelSliceSpec A) :
    (actualShiftLevelRawChart P).source = Subtype.val ⁻¹' P.normal.source := rfl

theorem actualShiftLevelRawChart_target (P : ActualShiftLevelSliceSpec A) :
    (actualShiftLevelRawChart P).target = P.window := rfl

theorem actualShiftLevelRawChart_apply (P : ActualShiftLevelSliceSpec A) (z : ActualShiftedZero x) :
    actualShiftLevelRawChart P z = (P.normal z.val).1.2 := rfl

theorem actualShiftLevelRawChart_symm_value (P : ActualShiftLevelSliceSpec A)
    (u : P.K) (hu : u ∈ P.window) : ((actualShiftLevelRawChart P).symm u).val = P.inc u :=
  actualShiftRawInverse_val P u hu

theorem actualShiftLevelRawChart_center_mem (P : ActualShiftLevelSliceSpec A) :
    P.center ∈ (actualShiftLevelRawChart P).source := P.center_mem

theorem actualShiftLevelRawChart_covers (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : z ∈ (actualShiftLevelRawChart (actualShiftLevelSliceAt A z)).source :=
  (actualShiftLevelSliceAt A z).center_mem

#print axioms actualShiftLevelSliceAt
#print axioms actualShiftLevelRawChart
#print axioms actualShiftLevelRawChart_symm_value
#print axioms actualShiftLevelRawChart_covers

/-- A single genuine five-dimensional real model for the original level. -/
abbrev ActualShiftLevelModel := EuclideanSpace ℝ (Fin 5)

private theorem originalCovector_finrank : Module.finrank ℝ Cov = 3 := by
  let R : Position →L[ℝ] Cov := innerSL ℝ
  have hR : Bijective R := ⟨fun a b h => by
    change rieszCovector a = rieszCovector b at h
    simpa only [rieszVector_covector] using congrArg rieszVector h,
    fun c => ⟨rieszVector c,rieszCovector_vector c⟩⟩
  exact (LinearEquiv.ofBijective R.toLinearMap hR).finrank_eq.symm.trans finrank_euclideanSpace_fin

private theorem originalLevelSlice_finrank (P : ActualShiftLevelSliceSpec A) :
    Module.finrank ℝ P.K = 5 := by
  have hW : Module.finrank ℝ W = 6 := by
    change Module.finrank ℝ (Position × Cov) = 6
    rw [Module.finrank_prod,originalCovector_finrank]
    have hp : Module.finrank ℝ Position = 3 := finrank_euclideanSpace_fin
    rw [hp]
  have hs := (actualAngularRadiusSplit P.q P.hq).toLinearEquiv.finrank_eq
  change Module.finrank ℝ W = Module.finrank ℝ (ℝ × P.K) at hs
  rw [hW,Module.finrank_prod,Module.finrank_self] at hs
  omega

/-- Only a linear change of the already genuine regular-level slice model. -/
def actualShiftLevelModelEquiv (P : ActualShiftLevelSliceSpec A) :
    P.K ≃L[ℝ] ActualShiftLevelModel :=
  ContinuousLinearEquiv.ofFinrankEq
    ((originalLevelSlice_finrank P).trans finrank_euclideanSpace_fin.symm)

/-- Global atlas charts built from the original literal normal-level
slices, not pulled back from an independent gauge decomposition. -/
def actualShiftLevelChart (P : ActualShiftLevelSliceSpec A) :
    OpenPartialHomeomorph (ActualShiftedZero x) ActualShiftLevelModel :=
  (actualShiftLevelRawChart P).trans
    (actualShiftLevelModelEquiv P).toHomeomorph.toOpenPartialHomeomorph

theorem actualShiftLevelChart_source (P : ActualShiftLevelSliceSpec A) :
    (actualShiftLevelChart P).source = Subtype.val ⁻¹' P.normal.source := by
  rw [actualShiftLevelChart,OpenPartialHomeomorph.trans_source]
  change (actualShiftLevelRawChart P).source ∩ (actualShiftLevelRawChart P) ⁻¹' univ = _
  rw [preimage_univ,inter_univ,actualShiftLevelRawChart_source]

theorem actualShiftLevelChart_target (P : ActualShiftLevelSliceSpec A) :
    (actualShiftLevelChart P).target = (actualShiftLevelModelEquiv P).symm ⁻¹' P.window := by
  rw [actualShiftLevelChart,OpenPartialHomeomorph.trans_target]
  change univ ∩ (actualShiftLevelModelEquiv P).symm ⁻¹' (actualShiftLevelRawChart P).target = _
  rw [univ_inter,actualShiftLevelRawChart_target]

theorem actualShiftLevelChart_apply (P : ActualShiftLevelSliceSpec A) (z : ActualShiftedZero x) :
    actualShiftLevelChart P z = actualShiftLevelModelEquiv P ((P.normal z.val).1.2) :=
  rfl

theorem actualShiftLevelChart_symm_value (P : ActualShiftLevelSliceSpec A)
    (u : ActualShiftLevelModel) (hu : u ∈ (actualShiftLevelChart P).target) :
    ((actualShiftLevelChart P).symm u).val = P.inc ((actualShiftLevelModelEquiv P).symm u) := by
  have hh : (actualShiftLevelModelEquiv P).symm u ∈ P.window := by
    rwa [actualShiftLevelChart_target] at hu
  exact actualShiftLevelRawChart_symm_value P _ hh

theorem actualShiftLevelChart_covers (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : z ∈ (actualShiftLevelChart (actualShiftLevelSliceAt A z)).source := by
  rw [actualShiftLevelChart_source]
  exact (actualShiftLevelSliceAt A z).center_mem

private theorem actualShiftLevelSliceTransition_smooth (P Q : ActualShiftLevelSliceSpec A) :
    ContDiffOn ℝ ∞ (fun k : P.K => (Q.normal (P.inc k)).1.2)
      (P.window ∩ P.inc ⁻¹' Q.normal.source) := by
  letI := actualCoadjointRotatedChartedSpace A
  let IC := ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
  let IS := ModelWithCorners.prod IC (𝓘(ℝ,OrthogonalPlane x))
  let IK := 𝓘(ℝ,P.K)
  let IN := 𝓘(ℝ,ActualShiftedNormalChartModel Q.q x)
  let U := P.window ∩ P.inc ⁻¹' Q.normal.source
  have hP₀ : ContMDiffOn IK IS ∞ P.inc P.window :=
    actualShiftedSliceInclusion_smooth A P.radiusChart P.g
  have hP : ContMDiffOn IK IS ∞ P.inc U := hP₀.mono (fun _ hu => hu.1)
  have hQ : ContMDiffOn IS IN ∞ Q.normal Q.normal.source :=
    actualNativeShiftedZeroChart_smooth A Q.radiusChart Q.g
  have h : ContDiffOn ℝ ∞ (Q.normal ∘ P.inc) U :=
    (hQ.comp hP (fun _ hu => hu.2)).contDiffOn
  have hf : ContDiff ℝ ∞ (fun w : ActualShiftedNormalChartModel Q.q x => w.1.2) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ActualShiftedNormalChartModel Q.q x →
      ActualAngularRadiusLevelModel Q.q)).snd
  exact hf.comp_contDiffOn h

/-- The genuine transition between any two of the common-model charts
is smooth on its complete actual overlap domain. -/
theorem actualShiftLevelChart_transition_smooth (P Q : ActualShiftLevelSliceSpec A) :
    ContDiffOn ℝ ∞ ((actualShiftLevelChart P).symm.trans (actualShiftLevelChart Q))
      ((actualShiftLevelChart P).symm.trans (actualShiftLevelChart Q)).source := by
  let CP := actualShiftLevelChart P
  let CQ := actualShiftLevelChart Q
  let L := (actualShiftLevelModelEquiv P).symm
  let M := actualShiftLevelModelEquiv Q
  let D := (CP.symm.trans CQ).source
  let U := P.window ∩ P.inc ⁻¹' Q.normal.source
  have hTarget (r : ActualShiftLevelModel) (hr : r ∈ D) : r ∈ CP.target := by
    change r ∈ (CP.symm.trans CQ).source at hr
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hr
    exact hr.1
  have hAt (r : ActualShiftLevelModel) (hr : r ∈ D) : (CP.symm r).val = P.inc (L r) :=
    actualShiftLevelChart_symm_value P r (hTarget r hr)
  have hMaps : MapsTo L D U := by
    intro r hr
    have hP := hTarget r hr
    have hQ : CP.symm r ∈ CQ.source := by
      change r ∈ (CP.symm.trans CQ).source at hr
      rw [OpenPartialHomeomorph.trans_source] at hr
      exact hr.2
    have ht : L r ∈ P.window := by
      change r ∈ (actualShiftLevelChart P).target at hP
      rwa [actualShiftLevelChart_target] at hP
    refine ⟨ht,?_⟩
    change CP.symm r ∈ (actualShiftLevelChart Q).source at hQ
    rw [actualShiftLevelChart_source] at hQ
    change P.inc (L r) ∈ Q.normal.source
    rw [← hAt r hr]
    exact hQ
  have h := (actualShiftLevelSliceTransition_smooth P Q).comp L.contDiff.contDiffOn hMaps
  have hs := M.contDiff.comp_contDiffOn h
  apply hs.congr
  intro r hr
  rw [OpenPartialHomeomorph.trans_apply,actualShiftLevelChart_apply Q,hAt r hr]
  rfl

/-- Actual charted-space structure on the actual shifted zero subtype. -/
@[reducible] def actualShiftLevelChartedSpace (A : NativeSO3CoadjointSpherePatch x hx) :
    ChartedSpace ActualShiftLevelModel (ActualShiftedZero x) where
  atlas := range (actualShiftLevelChart (A := A))
  chartAt z := actualShiftLevelChart (actualShiftLevelSliceAt A z)
  mem_chart_source z := actualShiftLevelChart_covers A z
  chart_mem_atlas z := mem_range_self (actualShiftLevelSliceAt A z)

/-- Genuine C∞ manifold in its actual inherited topology, supported by
independently proved original-chart overlaps rather than a transported gauge. -/
theorem actualShiftLevel_isManifold (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    IsManifold (𝓘(ℝ,ActualShiftLevelModel)) ∞ (ActualShiftedZero x) := by
  letI := actualShiftLevelChartedSpace A
  apply isManifold_of_contDiffOn (𝓘(ℝ,ActualShiftLevelModel)) ∞ (ActualShiftedZero x)
  rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ]
    using actualShiftLevelChart_transition_smooth P Q

theorem actualShiftLevel_chartAt (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    chartAt ActualShiftLevelModel z = actualShiftLevelChart (actualShiftLevelSliceAt A z) :=
  rfl

#print axioms actualShiftLevelModelEquiv
#print axioms actualShiftLevelChart_source
#print axioms actualShiftLevelChart_target
#print axioms actualShiftLevelChart_symm_value
#print axioms actualShiftLevelChart_transition_smooth
#print axioms actualShiftLevelChartedSpace
#print axioms actualShiftLevel_isManifold
#print axioms actualShiftLevel_chartAt

end CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
