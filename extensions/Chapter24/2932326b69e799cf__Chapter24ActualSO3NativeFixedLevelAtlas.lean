import CannasHarness.Chapter24ActualSO3NativeFixedRegularChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The smooth three-dimensional atlas of the original fixed angular
moment fiber, cut out in the actual native cotangent coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix IsManifold
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3AngularVectorRegular
  Chapter24ActualSO3NativeFixedCoadjointLevel Chapter24ActualSO3NativeFixedRegularChart

local notation "IP" => (𝓘(ℝ,Position))
local notation "IW" => (𝓘(ℝ,W))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))

variable {x : Position} {hx : x ≠ 0}

local instance kernelNormedGroup (p : ActualSO3NativeFixedLevel x) :
    NormedAddCommGroup (ActualSO3NativeFixedKer p) :=
  Submodule.normedAddCommGroup (actualAngularAxialDifferential p.val).ker
local instance kernelNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedKer p) :=
  Submodule.normedSpace (actualAngularAxialDifferential p.val).ker
local instance normalNormedSpace (p : ActualSO3NativeFixedLevel x) :
    NormedSpace ℝ (ActualSO3NativeFixedNormalModel p) := Prod.normedSpace

/-- Actual nonzero full angular rank normal chart at every fixed level point. -/
def actualSO3NativeFixedNormalAt (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    ActualSO3NativeFixedRegularChart hx p :=
  Classical.choice (actualSO3NativeFixedRegularChart_exists hx p)

private abbrev K (p : ActualSO3NativeFixedLevel x) := ActualSO3NativeFixedKer p

/-- The genuine open first-zero window, not a new quotient or topology. -/
def actualSO3NativeFixedSliceWindow {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) : Set (K p) :=
  (fun k => ((0 : Position),k)) ⁻¹' B.chart.target

theorem actualSO3NativeFixedSliceWindow_open {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) : IsOpen (actualSO3NativeFixedSliceWindow B) :=
  B.chart.open_target.preimage (continuous_const.prodMk continuous_id)

def actualSO3NativeFixedSliceCoordinates {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (k : K p) : W :=
  B.chart.symm (0,k)

theorem actualSO3NativeFixedSliceCoordinates_smooth {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) :
    ContDiffOn ℝ ∞ (actualSO3NativeFixedSliceCoordinates B) (actualSO3NativeFixedSliceWindow B) := by
  let L : K p →L[ℝ] ActualSO3NativeFixedNormalModel p :=
    ContinuousLinearMap.inr ℝ Position (K p)
  have hL : ContDiff ℝ ∞ (L : K p → ActualSO3NativeFixedNormalModel p) := L.contDiff
  exact B.inverse_smooth.comp hL.contDiffOn (fun _ h => h)

theorem actualSO3NativeFixedSlice_value {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (k : K p) (hk : k ∈ actualSO3NativeFixedSliceWindow B) :
    actualSO3AngularDual (cotPack (actualSO3NativeFixedSliceCoordinates B k)) =
      actualSO3NativeFixedValue x := by
  apply (actualSO3NativeFixedRegularChart_moment_iff hx p B _).mpr
  exact congrArg Prod.fst (B.chart.right_inv hk)

private def originalFixedForward {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (z : ActualSO3NativeFixedLevel x) : K p :=
  (B.chart (cotCoords z.val)).2

private def originalFixedInverse {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (k : K p) : ActualSO3NativeFixedLevel x := by
  classical
  exact if hk : k ∈ actualSO3NativeFixedSliceWindow B then
    ⟨cotPack (actualSO3NativeFixedSliceCoordinates B k),actualSO3NativeFixedSlice_value B k hk⟩
  else p

private theorem originalFixedInverse_value {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (k : K p) (hk : k ∈ actualSO3NativeFixedSliceWindow B) :
    (originalFixedInverse B k).val = cotPack (actualSO3NativeFixedSliceCoordinates B k) := by
  simp only [originalFixedInverse,dif_pos hk]

private theorem originalFixedForward_apply_full {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (z : ActualSO3NativeFixedLevel x) :
    B.chart (cotCoords z.val) = (0,originalFixedForward B z) := by
  apply Prod.ext
  · apply (actualSO3NativeFixedRegularChart_moment_iff hx p B (cotCoords z.val)).mp
    rw [cotPack_coords]
    exact z.property
  · rfl

private theorem originalFixedForward_mem {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (z : ActualSO3NativeFixedLevel x)
    (hz : cotCoords z.val ∈ B.chart.source) :
    originalFixedForward B z ∈ actualSO3NativeFixedSliceWindow B := by
  change ((0 : Position),originalFixedForward B z) ∈ B.chart.target
  rw [← originalFixedForward_apply_full]
  exact B.chart.map_source hz

/-- The induced actual first-zero chart on the original fixed fiber. -/
def actualSO3NativeFixedRawChart {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) :
    OpenPartialHomeomorph (ActualSO3NativeFixedLevel x) (K p) where
  toPartialEquiv := {
    toFun := originalFixedForward B
    invFun := originalFixedInverse B
    source := (cotCoords ∘ Subtype.val) ⁻¹' B.chart.source
    target := actualSO3NativeFixedSliceWindow B
    map_source' := fun z h => originalFixedForward_mem B z h
    map_target' := by
      intro k hk
      change cotCoords (originalFixedInverse B k).val ∈ B.chart.source
      rw [originalFixedInverse_value B k hk,cotCoords_pack]
      exact B.chart.map_target hk
    left_inv' := by
      intro z hz
      have H : cotCoords z.val ∈ B.chart.source := hz
      apply Subtype.ext
      change (originalFixedInverse B (originalFixedForward B z)).val = z.val
      rw [originalFixedInverse_value B _ (originalFixedForward_mem B z H)]
      change cotPack (B.chart.symm (0,originalFixedForward B z)) = z.val
      rw [← originalFixedForward_apply_full,B.chart.left_inv H,cotPack_coords]
    right_inv' := by
      intro k hk
      change (B.chart (cotCoords (originalFixedInverse B k).val)).2 = k
      rw [originalFixedInverse_value B k hk,cotCoords_pack]
      exact congrArg Prod.snd (B.chart.right_inv hk) }
  open_source := B.chart.open_source.preimage (cotCoords_smooth.continuous.comp continuous_subtype_val)
  open_target := actualSO3NativeFixedSliceWindow_open B
  continuousOn_toFun := by
    have hc : Continuous (cotCoords ∘ (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent)) :=
      cotCoords_smooth.continuous.comp continuous_subtype_val
    have h := B.chart.continuousOn.comp hc.continuousOn
      (s := (cotCoords ∘ (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent)) ⁻¹' B.chart.source)
      (fun _ hz => hz)
    exact h.snd
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (cotPack_smooth.continuous.comp_continuousOn
      (actualSO3NativeFixedSliceCoordinates_smooth B).continuousOn).congr
      (originalFixedInverse_value B)

private theorem fixedCovector_finrank : Module.finrank ℝ Cov = 3 := by
  let R : Position →L[ℝ] Cov := innerSL ℝ
  have hR : Bijective R := ⟨fun a b h => by
    change rieszCovector a = rieszCovector b at h
    simpa only [rieszVector_covector] using congrArg rieszVector h,
    fun c => ⟨rieszVector c,rieszCovector_vector c⟩⟩
  exact (LinearEquiv.ofBijective R.toLinearMap hR).finrank_eq.symm.trans finrank_euclideanSpace_fin

theorem actualSO3NativeFixedSlice_finrank (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    Module.finrank ℝ (K p) = 3 := by
  have hW : Module.finrank ℝ W = 6 := by
    have hP : Module.finrank ℝ Position = 3 := finrank_euclideanSpace_fin
    change Module.finrank ℝ (Position × Cov) = 6
    rw [Module.finrank_prod,hP,fixedCovector_finrank]
  have he := (actualSO3NativeFixedNormalSplit hx p).toLinearEquiv.finrank_eq
  change Module.finrank ℝ W = Module.finrank ℝ (Position × K p) at he
  have hp : Module.finrank ℝ Position = 3 := finrank_euclideanSpace_fin
  rw [hW,Module.finrank_prod,hp] at he
  omega

def actualSO3NativeFixedChartModelEquiv (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    K p ≃L[ℝ] Position :=
  ContinuousLinearEquiv.ofFinrankEq
    ((actualSO3NativeFixedSlice_finrank hx p).trans finrank_euclideanSpace_fin.symm)

/-- Actual original regular coordinate with common real three-dimensional model. -/
def actualSO3NativeFixedChart {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) :
    OpenPartialHomeomorph (ActualSO3NativeFixedLevel x) Position :=
  (actualSO3NativeFixedRawChart B).trans
    (actualSO3NativeFixedChartModelEquiv hx p).toHomeomorph.toOpenPartialHomeomorph

theorem actualSO3NativeFixedChart_source {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) :
    (actualSO3NativeFixedChart B).source = (cotCoords ∘ Subtype.val) ⁻¹' B.chart.source := by
  rw [actualSO3NativeFixedChart,OpenPartialHomeomorph.trans_source]
  change (cotCoords ∘ Subtype.val) ⁻¹' B.chart.source ∩
    (actualSO3NativeFixedRawChart B) ⁻¹' univ = _
  rw [preimage_univ,inter_univ]

theorem actualSO3NativeFixedChart_target {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) :
    (actualSO3NativeFixedChart B).target =
      (actualSO3NativeFixedChartModelEquiv hx p).symm ⁻¹' actualSO3NativeFixedSliceWindow B := by
  rw [actualSO3NativeFixedChart,OpenPartialHomeomorph.trans_target]
  change univ ∩ (actualSO3NativeFixedChartModelEquiv hx p).symm ⁻¹'
    actualSO3NativeFixedSliceWindow B = _
  rw [univ_inter]

theorem actualSO3NativeFixedChart_apply {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (z : ActualSO3NativeFixedLevel x) :
    actualSO3NativeFixedChart B z =
      actualSO3NativeFixedChartModelEquiv hx p (B.chart (cotCoords z.val)).2 := rfl

theorem actualSO3NativeFixedChart_symm_value {p : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (v : Position)
    (hv : v ∈ (actualSO3NativeFixedChart B).target) :
    ((actualSO3NativeFixedChart B).symm v).val =
      cotPack (actualSO3NativeFixedSliceCoordinates B ((actualSO3NativeFixedChartModelEquiv hx p).symm v)) := by
  have ht : (actualSO3NativeFixedChartModelEquiv hx p).symm v ∈ actualSO3NativeFixedSliceWindow B := by
    rwa [actualSO3NativeFixedChart_target] at hv
  exact originalFixedInverse_value B _ ht

/-- Full actual overlaps, from the actual cotangent normal charts. -/
theorem actualSO3NativeFixedChart_transition_smooth {p q : ActualSO3NativeFixedLevel x}
    (B : ActualSO3NativeFixedRegularChart hx p) (C : ActualSO3NativeFixedRegularChart hx q) :
    ContDiffOn ℝ ∞ ((actualSO3NativeFixedChart B).symm.trans (actualSO3NativeFixedChart C))
      ((actualSO3NativeFixedChart B).symm.trans (actualSO3NativeFixedChart C)).source := by
  let CP := actualSO3NativeFixedChart B
  let CQ := actualSO3NativeFixedChart C
  let D := (CP.symm.trans CQ).source
  let L := (actualSO3NativeFixedChartModelEquiv hx p).symm
  let R := actualSO3NativeFixedChartModelEquiv hx q
  have hT (v : Position) (hv : v ∈ D) : v ∈ CP.target := by
    change v ∈ (CP.symm.trans CQ).source at hv
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hv
    exact hv.1
  have hMap : MapsTo L D (actualSO3NativeFixedSliceWindow B) := by
    intro v hv
    have hv' := hT v hv
    change v ∈ (actualSO3NativeFixedChart B).target at hv'
    rwa [actualSO3NativeFixedChart_target] at hv'
  have hL : ContDiff ℝ ∞ (L : Position → K p) := L.contDiff
  have hB : ContDiffOn ℝ ∞ (actualSO3NativeFixedSliceCoordinates B ∘ L) D :=
    (actualSO3NativeFixedSliceCoordinates_smooth B).comp hL.contDiffOn hMap
  have hC : ContDiff ℝ ∞ (C.chart : W → ActualSO3NativeFixedNormalModel q) := by
    rw [C.formula]
    exact actualSO3NativeFixedNormalCoordinates_smooth hx q
  have hC' : ContDiff ℝ ∞ (fun w : W => R (C.chart w).2) := R.contDiff.comp hC.snd
  apply (hC'.comp_contDiffOn hB).congr
  intro v hv
  have hAt := actualSO3NativeFixedChart_symm_value B v (hT v hv)
  rw [OpenPartialHomeomorph.trans_apply,actualSO3NativeFixedChart_apply C,hAt,cotCoords_pack]
  rfl

/-- Inherited smooth original fiber atlas: no gauge or shifted quotient
chart occurs in its construction. -/
@[reducible] def actualSO3NativeFixedLevelChartedSpace (hx : x ≠ 0) :
    ChartedSpace Position (ActualSO3NativeFixedLevel x) where
  atlas := {e | ∃ p : ActualSO3NativeFixedLevel x,
    ∃ B : ActualSO3NativeFixedRegularChart hx p, e = actualSO3NativeFixedChart B}
  chartAt p := actualSO3NativeFixedChart (actualSO3NativeFixedNormalAt hx p)
  mem_chart_source p := by
    rw [actualSO3NativeFixedChart_source]
    exact (actualSO3NativeFixedNormalAt hx p).center_source
  chart_mem_atlas p := ⟨p,actualSO3NativeFixedNormalAt hx p,rfl⟩

theorem actualSO3NativeFixedLevel_isManifold (hx : x ≠ 0) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    IsManifold IP ∞ (ActualSO3NativeFixedLevel x) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  apply isManifold_of_contDiffOn IP ∞ (ActualSO3NativeFixedLevel x)
  rintro _ _ ⟨p,B,rfl⟩ ⟨q,C,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ]
    using actualSO3NativeFixedChart_transition_smooth B C

#print axioms actualSO3NativeFixedSlice_finrank
#print axioms actualSO3NativeFixedChart_source
#print axioms actualSO3NativeFixedChart_target
#print axioms actualSO3NativeFixedChart_symm_value
#print axioms actualSO3NativeFixedChart_transition_smooth
#print axioms actualSO3NativeFixedLevel_isManifold

end CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas
