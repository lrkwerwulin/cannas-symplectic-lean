import CannasHarness.Chapter11ActualS3NativeContactLocalTrivialization

/-! The local product is an actual Mathlib trivialization of the
projection on the embedded total space. The original restricted
two-form agrees with the same area coefficient in actual fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction Ch11ActualS3RadialTwo
open Bundle Set Function
open scoped Manifold ContDiff BigOperators

local instance ch11ContactActualTrivialization_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactActualTrivialization_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

private def actualOpenPartialOfSubtypeHomeomorph {Z Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] {U : Set Z} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (z₀ : Z) (y₀ : Y) :
    OpenPartialHomeomorph Z Y := by
  classical
  exact
    { toPartialEquiv :=
        { toFun := fun z => if hz : z ∈ U then (e ⟨z,hz⟩).1 else y₀
          invFun := fun y => if hy : y ∈ V then (e.symm ⟨y,hy⟩).1 else z₀
          source := U
          target := V
          map_source' := fun z hz => by simpa only [dif_pos hz] using (e ⟨z,hz⟩).2
          map_target' := fun y hy => by simpa only [dif_pos hy] using (e.symm ⟨y,hy⟩).2
          left_inv' := fun z hz => by
            simp only [dif_pos hz,dif_pos (e ⟨z,hz⟩).2, e.symm_apply_apply]
          right_inv' := fun y hy => by
            simp only [dif_pos hy,dif_pos (e.symm ⟨y,hy⟩).2,e.apply_symm_apply] }
      open_source := hU
      open_target := hV
      continuousOn_toFun := continuousOn_iff_continuous_restrict.2 <|
        (continuous_subtype_val.comp e.continuous).congr (fun z => by
          dsimp only [Set.restrict,Function.comp_def]
          rw [dif_pos z.2])
      continuousOn_invFun := continuousOn_iff_continuous_restrict.2 <|
        (continuous_subtype_val.comp e.symm.continuous).congr (fun y => by
          dsimp only [Set.restrict,Function.comp_def]
          rw [dif_pos y.2]) }

private theorem actual_open_partial_of_homeomorph_apply
    {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {U : Set Z} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (z₀ : Z) (y₀ : Y)
    {z : Z} (hz : z ∈ U) :
    actualOpenPartialOfSubtypeHomeomorph hU hV e z₀ y₀ z = (e ⟨z,hz⟩).1 := by
  classical
  change (if hz' : z ∈ U then (e ⟨z,hz'⟩).1 else y₀) = _
  rw [dif_pos hz]

private def actualS3NativeContactWindowHomeomorphToProductSet
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs) :
    actualS3NativeContactTotalWindow α s hs j ≃ₜ
      actualS3NativeContactBaseWindow α s hs j ×ˢ (univ : Set ActualContactFrameModel) :=
  (actualS3NativeContactWindowHomeomorph α hα s hs j c hc).trans
    (((Homeomorph.refl (actualS3NativeContactBaseWindow α s hs j)).prodCongr
      (Homeomorph.Set.univ ActualContactFrameModel).symm).trans
      (Homeomorph.Set.prod _ _).symm)

private theorem actual_s3_contact_product_set_homeomorph_apply
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs)
    (z : actualS3NativeContactTotalWindow α s hs j) :
    (actualS3NativeContactWindowHomeomorphToProductSet α hα s hs j c hc z).1 =
      (z.1.1.1,fun i => actualStereoNativeTangentChart s hs z.1.1.1 z.2.1 z.1.1.2 (j.succAbove i)) := by
  change (((actualS3NativeContactWindowHomeomorph α hα s hs j c hc z).1 : S3),
      (actualS3NativeContactWindowHomeomorph α hα s hs j c hc z).2) = _
  rw [actual_s3_native_contact_window_forward_is_true_retained_coordinates]

def actualS3NativeContactBundleTrivialization
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs) :
    Trivialization ActualContactFrameModel (actualS3NativeContactProjectionToBase α) := by
  let U := actualS3NativeContactBaseWindow α s hs j
  let e := actualS3NativeContactWindowHomeomorphToProductSet α hα s hs j c hc
  let z₀ := actualS3NativeContactTotalOfFiber α c 0
  let t := actualOpenPartialOfSubtypeHomeomorph (actual_s3_native_contact_total_window_is_open hα s hs j)
    ((actual_s3_native_contact_base_window_is_open hα s hs j).prod isOpen_univ) e z₀ (c,0)
  refine ⟨t,U,actual_s3_native_contact_base_window_is_open hα s hs j,rfl,rfl,?_⟩
  intro z hz
  have he := actual_open_partial_of_homeomorph_apply
    (actual_s3_native_contact_total_window_is_open hα s hs j)
    ((actual_s3_native_contact_base_window_is_open hα s hs j).prod isOpen_univ) e z₀ (c,0) hz
  exact congrArg Prod.fst (he.trans (actual_s3_contact_product_set_homeomorph_apply α hα s hs j c hc ⟨z,hz⟩))

theorem actual_s3_native_contact_bundle_trivialization_is_actual_retained_coordinates
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs)
    (z : ActualS3NativeContactTotal α) (hz : z ∈ actualS3NativeContactTotalWindow α s hs j) :
    actualS3NativeContactBundleTrivialization α hα s hs j c hc z =
      (z.1.1,fun i => actualStereoNativeTangentChart s hs z.1.1 hz.1 z.1.2 (j.succAbove i)) := by
  exact (actual_open_partial_of_homeomorph_apply
    (actual_s3_native_contact_total_window_is_open hα s hs j)
    ((actual_s3_native_contact_base_window_is_open hα s hs j).prod isOpen_univ)
    (actualS3NativeContactWindowHomeomorphToProductSet α hα s hs j c hc)
    (actualS3NativeContactTotalOfFiber α c 0) (c,0) hz).trans
      (actual_s3_contact_product_set_homeomorph_apply α hα s hs j c hc ⟨z,hz⟩)

def actualS3NativeContactFiberCoordinates (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (p : actualS3NativeContactBaseWindow α s hs j) :
    actualS3NativeContactPlane α p ≃L[ℝ] ActualContactFrameModel := by
  let l := actualS3NativeContactBaseWindowCovector α s hs j p
  let D := actualStereoNativeTangentChart s hs p p.2.1
  let L := (actualS3NativeContactPlaneTrueChartEquiv α s hs p p.2.1).trans
    (actualContactPivotEquiv l j p.2.2).symm
  refine { toLinearEquiv := L, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact continuous_pi (fun i => (continuous_apply (j.succAbove i)).comp
      (D.continuous.comp continuous_subtype_val))
  · apply Continuous.subtype_mk
    change Continuous (fun u : ActualContactFrameModel => D.symm (actualContactPivotSynthesis l j u))
    have hS : Continuous (fun u : ActualContactFrameModel => actualContactPivotSynthesis l j u) := by
      unfold actualContactPivotSynthesis
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    exact D.symm.continuous.comp hS

theorem actual_s3_native_contact_trivialization_fiber_is_continuous_linear_equiv
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs)
    (p : actualS3NativeContactBaseWindow α s hs j) (v : actualS3NativeContactPlane α p) :
    (actualS3NativeContactBundleTrivialization α hα s hs j c hc
        (actualS3NativeContactTotalOfFiber α p v)).2 =
      actualS3NativeContactFiberCoordinates α s hs j p v := by
  have hp : actualS3NativeContactTotalOfFiber α p v ∈ actualS3NativeContactTotalWindow α s hs j := p.2
  exact congrArg Prod.snd
    (actual_s3_native_contact_bundle_trivialization_is_actual_retained_coordinates α hα s hs j c hc
      (actualS3NativeContactTotalOfFiber α p v) hp)

theorem actual_s3_native_contact_fiber_synthesis_is_true_chart_value
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (j : Fin 3)
    (p : actualS3NativeContactBaseWindow α s hs j) (v : actualS3NativeContactPlane α p) :
    actualContactPivotSynthesis (actualS3NativeContactBaseWindowCovector α s hs j p) j
        (actualS3NativeContactFiberCoordinates α s hs j p v) =
      actualStereoNativeTangentChart s hs p p.2.1 (v : ActualS3Tangent p) := by
  let L := actualS3NativeContactPlaneTrueChartEquiv α s hs p p.2.1
  let e := actualContactPivotEquiv (actualS3NativeContactBaseWindowCovector α s hs j p) j p.2.2
  exact congrArg Subtype.val (e.apply_symm_apply (L v))

theorem actual_s3_native_contact_restricted_two_in_actual_trivialization
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (p : actualS3NativeContactBaseWindow α s hs j)
    (v w : actualS3NativeContactPlane α p) :
    actualS3NativeRestrictedContactTwo α B p ![v,w] =
      actualNativeAltStereoPullback B s hs ((actualStereo s hs) p)
        ![actualContactPivotSynthesis (actualS3NativeContactBaseWindowCovector α s hs j p) j
            (actualS3NativeContactFiberCoordinates α s hs j p v),
          actualContactPivotSynthesis (actualS3NativeContactBaseWindowCovector α s hs j p) j
            (actualS3NativeContactFiberCoordinates α s hs j p w)] := by
  rw [actual_s3_native_contact_fiber_synthesis_is_true_chart_value,
    actual_s3_native_contact_fiber_synthesis_is_true_chart_value,
    actual_s3_native_contact_restriction_on_true_slots]
  let D := actualStereoNativeTangentChart s hs p p.2.1
  let A := actualNativeAltStereoPullback B s hs
  have h := actual_native_alt_value_is_recovered_from_its_chart_pullback B s hs p p.2.1
  have hr := congrArg (fun L : ActualNativeAlternating 2 p => L ![
    (v : ActualS3Tangent p),(w : ActualS3Tangent p)]) h
  change B p ![(v : ActualS3Tangent p),(w : ActualS3Tangent p)] =
    A ((actualStereo s hs) p)
      (fun i => D (( ![(v : ActualS3Tangent p),(w : ActualS3Tangent p)] :
          Fin 2 → ActualS3Tangent p) i)) at hr
  rw [hr]
  apply congrArg (fun q : Fin 2 → X => A ((actualStereo s hs) p) q)
  funext i
  fin_cases i <;> rfl

def actualS3NativeContactPivotArea (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X) : ℝ :=
  actualNativeAltStereoPullback B s hs x
    ![actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j 0,
      actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j 1]

theorem actual_s3_native_contact_pivot_area_is_actual_restricted_form
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (p : actualS3NativeContactBaseWindow α s hs j) :
    actualS3NativeContactPivotArea α B s hs j ((actualStereo s hs) p) =
      actualS3NativeRestrictedContactTwo α B p ![
        actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2 0,
        actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2 1] := by
  rw [actualS3NativeContactPivotArea,actual_native_alt_stereo_pullback_at_covered_point B s hs p p.2.1,
    actual_s3_native_contact_restriction_on_true_slots]
  let D := actualStereoNativeTangentChart s hs p p.2.1
  let e := actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2
  have he (i : Fin 2) :
      D ((e i : actualS3NativeContactPlane α p) : ActualS3Tangent p) =
        actualContactPivotVector (actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)) j i :=
    actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p p.2.1 j p.2.2 i
  change B p (fun i => D.symm (![_,_] i)) = B p ![(e 0 : ActualS3Tangent p),(e 1 : ActualS3Tangent p)]
  rw [← he 0,← he 1]
  apply congrArg (fun q : Fin 2 → ActualS3Tangent p => B p q)
  funext i
  fin_cases i
  · exact D.symm_apply_apply (e 0 : ActualS3Tangent p)
  · exact D.symm_apply_apply (e 1 : ActualS3Tangent p)

theorem actual_s3_native_contact_pivot_area_smooth
    {α : NativeCotangentField} {B : ActualNativeAlternatingField 2}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeAltTwoSmooth B)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    ContDiffOn ℝ ∞ (actualS3NativeContactPivotArea α B s hs j) (actualS3ContactPivotOpen α s hs j) := by
  have hSmooth := actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback hB s hs
  have hs₀ := actual_s3_contact_pivot_coordinate_field_smooth hα s hs j 0
  have hs₁ := actual_s3_contact_pivot_coordinate_field_smooth hα s hs j 1
  have hContract : ContDiff ℝ ∞ (fun Ω : AltTwo => actualTwoContract Ω) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AltTwo) (F := X →L[ℝ] Cov) actualTwoContract
  have hCurried : ContDiff ℝ ∞ (fun x => actualTwoContract (actualNativeAltStereoPullback B s hs x)) :=
    hContract.comp hSmooth
  exact ((hCurried.contDiffOn.clm_apply hs₀).clm_apply hs₁).congr
    (fun x _ => (actual_two_contract_apply _ _ _).symm)

theorem actual_s3_native_contact_pivot_area_nonzero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (p : actualS3NativeContactBaseWindow α s hs j)
    (hRad : ∀ v : actualS3NativeContactPlane α p,
      (∀ w : actualS3NativeContactPlane α p, actualS3NativeRestrictedContactTwo α B p ![v,w] = 0) → v = 0) :
    actualS3NativeContactPivotArea α B s hs j ((actualStereo s hs) p) ≠ 0 := by
  let e := actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2
  let beta := actualS3NativeRestrictedContactTwo α B p
  intro h
  rw [actual_s3_native_contact_pivot_area_is_actual_restricted_form] at h
  change beta ![e 0,e 1] = 0 at h
  have h00 : beta ![e 0,e 0] = 0 :=
    beta.map_eq_zero_of_eq ![e 0,e 0] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
  have h₂ (w : actualS3NativeContactPlane α p) : beta ![e 0,w] = 0 := by
    let f := beta.toContinuousMultilinearMap.toMultilinearMap
    classical
    let A : actualS3NativeContactPlane α p →ₗ[ℝ] ℝ :=
      f.toLinearMap ![e 0,e 0] (1 : Fin 2)
    have hA (v : actualS3NativeContactPlane α p) : A v = beta ![e 0,v] := by
      change beta (Function.update ![e 0,e 0] 1 v) = _
      apply congrArg (fun q : Fin 2 → actualS3NativeContactPlane α p => beta q)
      funext i
      fin_cases i
      · change Function.update ![e 0,e 0] (1 : Fin 2) v 0 = e 0
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rfl
      · change Function.update ![e 0,e 0] (1 : Fin 2) v 1 = v
        rw [Function.update_self]
    have hzero : A = 0 := by
      apply e.ext
      intro i
      rw [hA]
      fin_cases i
      · exact h00
      · exact h
    rw [← hA,hzero]
    rfl
  exact (e.ne_zero 0) (hRad (e 0) h₂)

theorem actual_s3_native_positive_primitive_pivot_has_smooth_nonzero_area
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p))
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    ContDiffOn ℝ ∞ (actualS3NativeContactPivotArea α (actualS3NativeVolumeContraction γ V) s hs j)
      (actualS3ContactPivotOpen α s hs j) ∧
    ∀ x ∈ actualS3ContactPivotOpen α s hs j,
      actualS3NativeContactPivotArea α (actualS3NativeVolumeContraction γ V) s hs j x ≠ 0 := by
  let B := actualS3NativeVolumeContraction γ V
  let R := actualS3NativeNormalizedPositiveField α V
  have hB : ActualS3NativeAltTwoSmooth B := (actualS3NativeSmoothVolumeContraction γ V hγ hV).2
  refine ⟨actual_s3_native_contact_pivot_area_smooth hα hB s hs j,?_⟩
  intro x hx
  let a := actualStereo s hs
  have hxt : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hpx : a (a.symm x) = x := a.right_inv hxt
  let p : actualS3NativeContactBaseWindow α s hs j :=
    ⟨a.symm x,a.symm.map_source hxt,by
      change a (a.symm x) ∈ actualS3ContactPivotOpen α s hs j
      rwa [hpx]⟩
  obtain ⟨_,hR1,hRB,_,hμ,_,_⟩ :=
    actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume α γ V
      hα hγ hV hEq hVol hPos
  have h := actual_s3_native_contact_pivot_area_nonzero α B s hs j p
    (actual_s3_native_contact_restriction_has_trivial_left_radical α B R p (hμ p) (hR1 p) (hRB p))
  change actualS3NativeContactPivotArea α B s hs j (a (a.symm x)) ≠ 0 at h
  rw [hpx] at h
  exact h

#print axioms actualS3NativeContactBundleTrivialization
#print axioms actual_s3_native_contact_bundle_trivialization_is_actual_retained_coordinates
#print axioms actual_s3_native_contact_trivialization_fiber_is_continuous_linear_equiv
#print axioms actual_s3_native_contact_restricted_two_in_actual_trivialization
#print axioms actual_s3_native_contact_pivot_area_is_actual_restricted_form
#print axioms actual_s3_native_contact_pivot_area_smooth
#print axioms actual_s3_native_contact_pivot_area_nonzero
#print axioms actual_s3_native_positive_primitive_pivot_has_smooth_nonzero_area
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
