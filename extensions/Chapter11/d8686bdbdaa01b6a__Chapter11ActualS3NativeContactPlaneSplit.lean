import CannasHarness.Chapter11ActualS3NativeTopContractionInjective
import CannasHarness.Chapter11ActualS3NativeNormalizedContactField

/-! The genuine native contact-plane splitting on the original S³.
The nonzero actual wedge separates tangent vectors. Its Reeb kernel
is the real line of the same normalized field, complemented by the
actual covector kernel, with two continuous linear projections whose
literal true-chart representatives vary smoothly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open scoped Manifold ContDiff BigOperators

local instance ch11NativeContactPlaneSplit_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactPlaneSplit_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeContactPlane (α : NativeCotangentField) (p : S3) : Submodule ℝ (ActualS3Tangent p) :=
  (α p).toLinearMap.ker

def actualS3NativeReebLine (R : ActualS3NativeTangentField) (p : S3) : Submodule ℝ (ActualS3Tangent p) :=
  Submodule.span ℝ {R p}

def actualS3NativeTwoLeftKernel (B : ActualNativeAlternatingField 2)
    (p : S3) : Submodule ℝ (ActualS3Tangent p) where
  carrier := {v | ∀ u, B p ![v,u] = 0}
  zero_mem' := by
    intro u
    simpa only [zero_smul] using (B p).vecCons_smul ![u] (0 : ℝ) (0 : ActualS3Tangent p)
  add_mem' := by
    intro v w hv hw u
    change B p (Matrix.vecCons (v + w) ![u]) = 0
    rw [ContinuousAlternatingMap.vecCons_add]
    change B p ![v,u] + B p ![w,u] = 0
    rw [hv u,hw u,add_zero]
  smul_mem' := by
    intro c v hv u
    change B p (Matrix.vecCons (c • v) ![u]) = 0
    rw [ContinuousAlternatingMap.vecCons_smul]
    change c • B p ![v,u] = 0
    rw [hv u,smul_zero]

theorem actual_s3_native_wedge_left_slots_on_two_kernel
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (p : S3) (v : ActualS3Tangent p) (hv : v ∈ actualS3NativeTwoLeftKernel B p)
    (w : Fin 2 → ActualS3Tangent p) :
    actualS3NativeWedgeOneTwo α B p (Matrix.vecCons v w) = α p v * B p w := by
  let m := Matrix.vecCons v w
  have h0 : (0 : Fin 3).removeNth m = w := by
    funext j
    fin_cases j <;> rfl
  have h1 : (1 : Fin 3).removeNth m = ![v,w 1] := by
    funext j
    fin_cases j <;> rfl
  have h2 : (2 : Fin 3).removeNth m = ![v,w 0] := by
    funext j
    fin_cases j <;> rfl
  change ∀ u, B p ![v,u] = 0 at hv
  change actualTopologicalWedgeOneTwo (α p) (B p) m = _
  rw [actual_topological_wedge_one_two_omitted_slots,Fin.sum_univ_three,h0,h1,h2,hv (w 1),hv (w 0)]
  simp [m]

theorem actual_s3_native_two_left_kernel_eq_reeb_line
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (p : S3)
    (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0)
    (hR : α p (R p) = 1) (hB : R p ∈ actualS3NativeTwoLeftKernel B p) :
    actualS3NativeTwoLeftKernel B p = actualS3NativeReebLine R p := by
  let μ := actualS3NativeWedgeOneTwo α B
  have hslot (w : Fin 2 → ActualS3Tangent p) : μ p (Matrix.vecCons (R p) w) = B p w := by
    change actualS3NativeWedgeOneTwo α B p (Matrix.vecCons (R p) w) = _
    rw [actual_s3_native_wedge_left_slots_on_two_kernel α B p (R p) hB,hR,one_mul]
  apply Submodule.ext
  intro v
  constructor
  · intro hv
    have he : v = (α p v) • R p := by
      apply actual_s3_native_top_left_slots_separate_tangent_vectors μ p hμ
      intro w
      calc
        μ p (Matrix.vecCons v w) = α p v * B p w :=
          actual_s3_native_wedge_left_slots_on_two_kernel α B p v hv w
        _ = (α p v) • μ p (Matrix.vecCons (R p) w) := by rw [hslot,smul_eq_mul]
        _ = μ p (Matrix.vecCons ((α p v) • R p) w) :=
          ((μ p).vecCons_smul w (α p v) (R p)).symm
    exact Submodule.mem_span_singleton.mpr ⟨α p v,he.symm⟩
  · intro hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [← hc]
    exact (actualS3NativeTwoLeftKernel B p).smul_mem c hB

def actualS3NativeReebProjection (α : NativeCotangentField)
    (R : ActualS3NativeTangentField) (p : S3) : ActualS3Tangent p →L[ℝ] ActualS3Tangent p :=
  (α p).smulRight (R p)

def actualS3NativeContactProjection (α : NativeCotangentField)
    (R : ActualS3NativeTangentField) (p : S3) : ActualS3Tangent p →L[ℝ] ActualS3Tangent p :=
  ContinuousLinearMap.id ℝ _ - actualS3NativeReebProjection α R p

theorem actual_s3_native_contact_projection_mem_plane
    (α : NativeCotangentField) (R : ActualS3NativeTangentField) (p : S3)
    (hR : α p (R p) = 1) (v : ActualS3Tangent p) :
    actualS3NativeContactProjection α R p v ∈ actualS3NativeContactPlane α p := by
  change α p (v - (α p v) • R p) = 0
  rw [map_sub,map_smul,hR,smul_eq_mul,mul_one,sub_self]

theorem actual_s3_native_contact_and_reeb_projections_give_decomposition
    (α : NativeCotangentField) (R : ActualS3NativeTangentField) (p : S3)
    (hR : α p (R p) = 1) (v : ActualS3Tangent p) :
    actualS3NativeContactProjection α R p v ∈ actualS3NativeContactPlane α p ∧
    actualS3NativeReebProjection α R p v ∈ actualS3NativeReebLine R p ∧
      actualS3NativeContactProjection α R p v + actualS3NativeReebProjection α R p v = v := by
  exact ⟨actual_s3_native_contact_projection_mem_plane α R p hR v,
    Submodule.mem_span_singleton.mpr ⟨α p v,rfl⟩, sub_add_cancel _ _⟩

theorem actual_s3_native_contact_plane_is_complement_to_reeb_line
    (α : NativeCotangentField) (R : ActualS3NativeTangentField) (p : S3)
    (hR : α p (R p) = 1) :
    IsCompl (actualS3NativeContactPlane α p) (actualS3NativeReebLine R p) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hline
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
    have hα : α p v = 0 := hv
    rw [← hc,map_smul,hR,smul_eq_mul,mul_one] at hα
    rw [← hc,hα,zero_smul]
  · rw [codisjoint_iff]
    apply top_unique
    intro v _
    obtain ⟨hplane,hline,hsum⟩ := actual_s3_native_contact_and_reeb_projections_give_decomposition α R p hR v
    exact Submodule.mem_sup.mpr ⟨_,hplane,_,hline,hsum⟩

theorem actual_s3_native_contact_and_reeb_projection_ranges
    (α : NativeCotangentField) (R : ActualS3NativeTangentField) (p : S3)
    (hR : α p (R p) = 1) :
    (actualS3NativeContactProjection α R p).toLinearMap.range = actualS3NativeContactPlane α p ∧
    (actualS3NativeReebProjection α R p).toLinearMap.range = actualS3NativeReebLine R p := by
  constructor
  · apply Submodule.ext
    intro v
    constructor
    · rintro ⟨w,rfl⟩
      exact actual_s3_native_contact_projection_mem_plane α R p hR w
    · intro hv
      refine ⟨v,?_⟩
      have h : α p v = 0 := hv
      change v - (α p v) • R p = v
      rw [h,zero_smul,sub_zero]
  · apply Submodule.ext
    intro v
    constructor
    · rintro ⟨w,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨α p w,rfl⟩
    · intro hv
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      refine ⟨a • R p,?_⟩
      change (α p (a • R p)) • R p = a • R p
      rw [map_smul,hR,smul_eq_mul,mul_one]

def actualS3NativeTangentEndInTrueStereo
    (P : ∀ p : S3, ActualS3Tangent p →L[ℝ] ActualS3Tangent p)
    (s : ℝ) (hs : s^2 = 1) (x : X) : X →L[ℝ] X :=
  let a := actualStereo s hs
  let hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  D.toContinuousLinearMap.comp ((P p).comp D.symm.toContinuousLinearMap)

theorem actual_s3_native_projections_have_true_chart_formulas
    (α : NativeCotangentField) (R : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    let Q := (actualS3NativeCovectorPullback α s hs x).smulRight (actualS3NativeVectorInTrueStereo R s hs x)
    actualS3NativeTangentEndInTrueStereo (actualS3NativeReebProjection α R) s hs x = Q ∧
      actualS3NativeTangentEndInTrueStereo (actualS3NativeContactProjection α R) s hs x =
        ContinuousLinearMap.id ℝ X - Q := by
  let a := actualStereo s hs
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change D ((α p (D.symm v)) • R p) = (α p (D.symm v)) • D (R p)
    rw [map_smul]
  · apply ContinuousLinearMap.ext
    intro v
    change D (D.symm v - (α p (D.symm v)) • R p) = v - (α p (D.symm v)) • D (R p)
    rw [map_sub,map_smul,ContinuousLinearEquiv.apply_symm_apply]

theorem actual_s3_native_splitting_projections_vary_smoothly_in_true_charts
    {α : NativeCotangentField} {R : ActualS3NativeTangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hR : ActualS3NativeVectorSmoothInTrueCharts R)
    (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeReebProjection α R) s hs) ∧
      ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeContactProjection α R) s hs) := by
  let L : Cov →L[ℝ] X →L[ℝ] X →L[ℝ] X := ContinuousLinearMap.smulRightL ℝ X X
  let Q : X → X →L[ℝ] X :=
    fun x => (actualS3NativeCovectorPullback α s hs x).smulRight (actualS3NativeVectorInTrueStereo R s hs x)
  have hL : ContDiff ℝ ∞ (fun c : Cov => L c) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Cov) (F := X →L[ℝ] X →L[ℝ] X) L
  have hαL : ContDiff ℝ ∞ (fun x => L (actualS3NativeCovectorPullback α s hs x)) :=
    hL.comp (hα s hs)
  have hQ : ContDiff ℝ ∞ Q := hαL.clm_apply (hR s hs)
  have h1 : actualS3NativeTangentEndInTrueStereo (actualS3NativeReebProjection α R) s hs = Q :=
    funext fun x => (actual_s3_native_projections_have_true_chart_formulas α R s hs x).1
  have h2 : actualS3NativeTangentEndInTrueStereo (actualS3NativeContactProjection α R) s hs =
      fun x => ContinuousLinearMap.id ℝ X - Q x :=
    funext fun x => (actual_s3_native_projections_have_true_chart_formulas α R s hs x).2
  rw [h1,h2]
  exact ⟨hQ,contDiff_const.sub hQ⟩

def ActualS3NativeReebEquations (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) : Prop :=
  (∀ p, α p (R p) = 1) ∧ ∀ p, R p ∈ actualS3NativeTwoLeftKernel B p

theorem actual_s3_native_reeb_solution_is_unique_for_same_nonzero_wedge
    {α : NativeCotangentField} {B : ActualNativeAlternatingField 2}
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    {R S : ActualS3NativeTangentField}
    (hR : ActualS3NativeReebEquations α B R) (hS : ActualS3NativeReebEquations α B S) :
    R = S := by
  funext p
  apply actual_s3_native_top_left_slots_separate_tangent_vectors (actualS3NativeWedgeOneTwo α B) p (hμ p)
  intro w
  rw [actual_s3_native_wedge_left_slots_on_two_kernel α B p (R p) (hR.2 p),
    actual_s3_native_wedge_left_slots_on_two_kernel α B p (S p) (hS.2 p),hR.1 p,hS.1 p]

theorem actual_s3_native_positive_primitive_gives_smooth_contact_plane_split_and_unique_reeb
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p)) :
    let R := actualS3NativeNormalizedPositiveField α V
    let B := actualS3NativeVolumeContraction γ V
    (∀ p, actualS3NativeTwoLeftKernel B p = actualS3NativeReebLine R p ∧
      IsCompl (actualS3NativeContactPlane α p) (actualS3NativeReebLine R p)) ∧
    (∀ (s : ℝ) (hs : s^2 = 1),
      ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeReebProjection α R) s hs) ∧
      ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeContactProjection α R) s hs)) ∧
    ∃! S : ActualS3NativeTangentField, ActualS3NativeReebEquations α B S := by
  let R := actualS3NativeNormalizedPositiveField α V
  let B := actualS3NativeVolumeContraction γ V
  obtain ⟨hRS,hR1,hRB,_,hμ,_,_⟩ :=
    actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume α γ V
      hα hγ hV hEq hVol hPos
  have hR : ActualS3NativeReebEquations α B R := ⟨hR1,hRB⟩
  refine ⟨fun p => ⟨actual_s3_native_two_left_kernel_eq_reeb_line α B R p (hμ p) (hR1 p) (hR.2 p),
      actual_s3_native_contact_plane_is_complement_to_reeb_line α R p (hR1 p)⟩,
    actual_s3_native_splitting_projections_vary_smoothly_in_true_charts hα hRS, ?_⟩
  exact ⟨R,hR,fun S hS => actual_s3_native_reeb_solution_is_unique_for_same_nonzero_wedge hμ hS hR⟩

#print axioms actual_s3_native_wedge_left_slots_on_two_kernel
#print axioms actual_s3_native_two_left_kernel_eq_reeb_line
#print axioms actual_s3_native_contact_projection_mem_plane
#print axioms actual_s3_native_contact_and_reeb_projections_give_decomposition
#print axioms actual_s3_native_contact_plane_is_complement_to_reeb_line
#print axioms actual_s3_native_contact_and_reeb_projection_ranges
#print axioms actual_s3_native_projections_have_true_chart_formulas
#print axioms actual_s3_native_splitting_projections_vary_smoothly_in_true_charts
#print axioms actual_s3_native_reeb_solution_is_unique_for_same_nonzero_wedge
#print axioms actual_s3_native_positive_primitive_gives_smooth_contact_plane_split_and_unique_reeb
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
