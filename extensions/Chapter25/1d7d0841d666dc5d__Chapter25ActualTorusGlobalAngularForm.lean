import CannasHarness.Chapter25ActualTorusWindingNative
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! The genuine global fiber angular form of the original trivial radian
circle bundle. Native tangent chart translations glue the same coordinate
covector, giving a smooth section of Mathlib's actual cotangent Hom bundle.
Its actual winding pullback is an equality of global smooth native forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology Bundle
namespace CannasHarness.Chapter25ActualTorusGlobalAngularForm
open Chapter25ActualTorusWindingGauge Chapter25ActualTorusWindingNative
open Smooth.Chapter23NativeAddCircleAtlas

local notation "HC" => (ModelProd ℝ (ModelProd ℝ ℝ))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))
abbrev Cov := CoverTotal →L[ℝ] ℝ

theorem actualNativeTotal_C1 (p : ℝ) (hp : 0 < p) :
    letI := actualAddCircleChartedSpace p hp
    IsManifold IT 1 (Total p) := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT ∞ (Total p) := actualNativeTotal_isManifold p hp
  exact IsManifold.of_le (n := ∞) (by simp)

private theorem totalClass_add_angular (p : ℝ) (x y : CoverTotal) :
    totalClass p (x+y) = totalClass p x+totalClass p y := rfl

private theorem totalClass_sub_angular (p : ℝ) (x y : CoverTotal) :
    totalClass p (x-y) = totalClass p x-totalClass p y := rfl

private theorem nativeRange (p : ℝ) (hp : 0 < p) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    Set.range IT = (univ : Set CoverTotal) := by
  simp [modelWithCornersSelf_coe]

/-- Genuine transition between any two preferred product charts at a common
point, not necessarily the chart centers. The difference is a fixed deck
translate on an actual neighborhood. -/
theorem nativeAngular_chart_overlap_translation (p : ℝ) (hp : 0 < p)
    (a b z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    z ∈ (extChartAt IT a).source → z ∈ (extChartAt IT b).source →
    ∃ d : CoverTotal, totalClass p d = 0 ∧
      ((extChartAt IT b) ∘ (extChartAt IT a).symm) =ᶠ[𝓝 (extChartAt IT a z)] (fun x ↦ x+d) := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro ha hb
  let e := chartAt HC a
  let f := chartAt HC b
  have h₁ : z ∈ e.source := by rwa [← extChartAt_source IT]
  have h₂ : z ∈ f.source := by rwa [← extChartAt_source IT]
  let x : CoverTotal := e z
  let y : CoverTotal := f z
  let d := y-x
  have hx : totalClass p x = z := by
    rw [← nativeChartInverse_is_totalClass p hp a x]
    exact e.left_inv h₁
  have hy : totalClass p y = z := by
    rw [← nativeChartInverse_is_totalClass p hp b y]
    exact f.left_inv h₂
  have hd : totalClass p d = 0 := by
    change totalClass p (y-x) = 0
    rw [totalClass_sub_angular,hx,hy,sub_self]
  refine ⟨d,hd,?_⟩
  have hyT : y ∈ f.target := f.map_source h₂
  have hA : ContinuousAt (fun t : CoverTotal ↦ t+d) x := continuousAt_id.add continuousAt_const
  have hcenter : x+d = y := by
    change x+(y-x)=y
    rw [add_comm,sub_add_cancel]
  have hB : f.target ∈ 𝓝 (x+d) := by
    rw [hcenter]
    exact f.open_target.mem_nhds hyT
  have hnear : ∀ᶠ t in 𝓝 x, t+d ∈ f.target := hA hB
  change ((extChartAt IT b) ∘ (extChartAt IT a).symm) =ᶠ[𝓝 x] (fun t ↦ t+d)
  filter_upwards [hnear] with t ht
  change f (totalClass p t) = t+d
  have he : totalClass p (t+d) = totalClass p t := by
    rw [totalClass_add_angular,hd,add_zero]
  rw [← he,← nativeChartInverse_is_totalClass p hp b (t+d)]
  exact f.right_inv ht

/-- Actual tangent transition of the native vector bundle is identity on
the whole chart overlap, not just at the chart centers. -/
theorem nativeAngular_tangent_transition_identity (p : ℝ) (hp : 0 < p)
    (a b z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    z ∈ (extChartAt IT a).source → z ∈ (extChartAt IT b).source →
    tangentCoordChange IT a b z = ContinuousLinearMap.id ℝ CoverTotal := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro ha hb
  obtain ⟨d,_,hd⟩ := nativeAngular_chart_overlap_translation p hp a b z ha hb
  rw [tangentCoordChange_def,nativeRange p hp,fderivWithin_univ,hd.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜:=ℝ) (extChartAt IT a z)).add_const d).fderiv

abbrev OneFiber (p : ℝ) (hp : 0 < p) (z : Total p) :=
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  TangentSpace IT z →L[ℝ] (Bundle.Trivial (Total p) ℝ) z

abbrev OneField (p : ℝ) (hp : 0 < p) := ∀ z : Total p, OneFiber p hp z
abbrev OneTotal (p : ℝ) (hp : 0 < p) := Bundle.TotalSpace Cov (OneFiber p hp)

def oneSection (p : ℝ) (hp : 0 < p) (α : OneField p hp) (z : Total p) : OneTotal p hp :=
  ⟨z,α z⟩

abbrev OneSmooth (p : ℝ) (hp : 0 < p) (α : OneField p hp) : Prop :=
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  ContMDiff IT (ModelWithCorners.prod IT 𝓘(ℝ,Cov)) ∞ (oneSection p hp α)

abbrev NativeSmoothOne (p : ℝ) (hp : 0 < p) := {α : OneField p hp // OneSmooth p hp α}

/-- Glue the constant covector by the actual native tangent chart at each
point. The following identities certify all overlap and smoothness data. -/
def coordinateOneField (p : ℝ) (hp : 0 < p) (A : Cov) : OneField p hp := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  exact fun z ↦ A.comp ((trivializationAt CoverTotal (TangentSpace IT) z).continuousLinearMapAt ℝ z)

theorem coordinateOneField_in_preferred_tangent (p : ℝ) (hp : 0 < p) (A : Cov) (z : Total p) :
    coordinateOneField p hp A z = A := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  have hz : z ∈ (extChartAt IT z).source := by
    rw [extChartAt_source]
    exact mem_chart_source HC z
  unfold coordinateOneField
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := IT) (mem_chart_source HC z)]
  change A.comp (tangentCoordChange IT z z z) = A
  rw [nativeAngular_tangent_transition_identity p hp z z z hz hz,ContinuousLinearMap.comp_id]

/-- In every true preferred Hom trivialization on its chart domain the
coefficients of the assembled section are the same constant. -/
theorem coordinateOneField_in_actual_Hom_chart (p : ℝ) (hp : 0 < p) (A : Cov)
    (a z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    z ∈ (chartAt HC a).source →
    ContinuousLinearMap.inCoordinates CoverTotal (TangentSpace IT) ℝ (Bundle.Trivial (Total p) ℝ)
      a z a z (coordinateOneField p hp A z) = A := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro hz
  have hz₁ : z ∈ (extChartAt IT a).source := by rwa [extChartAt_source]
  have hz₂ : z ∈ (extChartAt IT z).source := by
    rw [extChartAt_source]
    exact mem_chart_source HC z
  have ht : (trivializationAt CoverTotal (TangentSpace IT) a).symmL ℝ z =
      ContinuousLinearMap.id ℝ CoverTotal := by
    rw [TangentBundle.symmL_trivializationAt_eq_core (I := IT) hz]
    exact nativeAngular_tangent_transition_identity p hp a z z hz₁ hz₂
  simp only [ContinuousLinearMap.inCoordinates,Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,ht,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id,coordinateOneField_in_preferred_tangent]

theorem coordinateOneField_smooth (p : ℝ) (hp : 0 < p) (A : Cov) :
    OneSmooth p hp (coordinateOneField p hp A) := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro z
  refine (contMDiffAt_hom_bundle (F₁ := CoverTotal) (E₁ := TangentSpace IT)
    (F₂ := ℝ) (E₂ := Bundle.Trivial (Total p) ℝ) (IB := IT) (IM := IT) (n := ∞)
    (oneSection p hp (coordinateOneField p hp A))).2 ⟨contMDiffAt_id,?_⟩
  change ContMDiffAt IT 𝓘(ℝ,Cov) ∞
    (fun y ↦ ContinuousLinearMap.inCoordinates CoverTotal (TangentSpace IT) ℝ
      (Bundle.Trivial (Total p) ℝ) z y z y (coordinateOneField p hp A y)) z
  apply (contMDiffAt_const (c := A)).congr_of_eventuallyEq
  filter_upwards [(chartAt HC z).open_source.mem_nhds (mem_chart_source HC z)] with y hy
  exact coordinateOneField_in_actual_Hom_chart p hp A z y hy

def coordinateNativeOne (p : ℝ) (hp : 0 < p) (A : Cov) : NativeSmoothOne p hp :=
  ⟨coordinateOneField p hp A,coordinateOneField_smooth p hp A⟩

def fiberAngularForm (p : ℝ) (hp : 0 < p) : NativeSmoothOne p hp :=
  coordinateNativeOne p hp fiberCovector

def globalDx (p : ℝ) (hp : 0 < p) : NativeSmoothOne p hp := coordinateNativeOne p hp baseXCovector
def globalDy (p : ℝ) (hp : 0 < p) : NativeSmoothOne p hp := coordinateNativeOne p hp baseYCovector

theorem fiberAngularForm_value_on_native_vertical_unit (p : ℝ) (hp : 0 < p) (z : Total p) :
    (fiberAngularForm p hp).val z (1,0,0) = 1 := by
  change coordinateOneField p hp fiberCovector z (1,0,0) = _
  rw [coordinateOneField_in_preferred_tangent]
  rfl

/-- Actual pullback of the global angular field by the original inverse
winding gauge, using the true manifold derivative at every point. -/
def inverseWindingPullbackField (p : ℝ) (hp : 0 < p) (k l : ℤ) : OneField p hp := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  exact fun z ↦ ((fiberAngularForm p hp).val ((windingGaugeHomeomorph p k l).symm z)).comp
    (mfderiv IT IT ((windingGaugeHomeomorph p k l).symm : Total p → Total p) z)

theorem inverseWinding_global_field_identity (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    inverseWindingPullbackField p hp k l =
      coordinateOneField p hp (fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector)) := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  funext z
  change (coordinateOneField p hp fiberCovector ((windingGaugeHomeomorph p k l).symm z)).comp
      (mfderiv IT IT ((windingGaugeHomeomorph p k l).symm : Total p → Total p) z) =
    coordinateOneField p hp (fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector)) z
  rw [coordinateOneField_in_preferred_tangent, coordinateOneField_in_preferred_tangent]
  exact actual_native_inverseGauge_covector_pullback p hp k l z

def inverseWindingGlobalPullback (p : ℝ) (hp : 0 < p) (k l : ℤ) : NativeSmoothOne p hp :=
  ⟨inverseWindingPullbackField p hp k l,by
    rw [inverseWinding_global_field_identity]
    exact coordinateOneField_smooth _ _ _⟩

/-- Equality of global smooth native one-forms, not a pointwise restatement
of a covering calculation. -/
theorem inverseWinding_global_angular_identity (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    inverseWindingGlobalPullback p hp k l =
      coordinateNativeOne p hp (fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector)) :=
  Subtype.ext (inverseWinding_global_field_identity p hp k l)

/-- Read the actual smooth section in an actual preferred product chart,
using the actual tangent and trivial target bundle coordinates. -/
def chartOne (p : ℝ) (hp : 0 < p) (a : Total p) (α : NativeSmoothOne p hp) (x : CoverTotal) : Cov := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  let z := (chartAt HC a).symm x
  exact ContinuousLinearMap.inCoordinates CoverTotal (TangentSpace IT) ℝ
    (Bundle.Trivial (Total p) ℝ) a z a z (α.val z)

theorem chartOne_coordinateNativeOne_eventually_const (p : ℝ) (hp : 0 < p)
    (a : Total p) (A : Cov) (x : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    x ∈ (chartAt HC a).target →
    chartOne p hp a (coordinateNativeOne p hp A) =ᶠ[𝓝 x] fun _ ↦ A := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro hx
  filter_upwards [(chartAt HC a).open_target.mem_nhds hx] with y hy
  exact coordinateOneField_in_actual_Hom_chart p hp A a ((chartAt HC a).symm y)
    ((chartAt HC a).map_target hy)

/-- The literal alternating coordinate exterior derivative. This uses the
actual native chart read on the true chart domain. -/
def chartExterior (p : ℝ) (hp : 0 < p) (a : Total p) (α : NativeSmoothOne p hp)
    (x u v : CoverTotal) : ℝ :=
  (fderiv ℝ (chartOne p hp a α) x u) v-(fderiv ℝ (chartOne p hp a α) x v) u

theorem coordinateNativeOne_flat_in_actual_charts (p : ℝ) (hp : 0 < p)
    (a : Total p) (A : Cov) (x u v : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    x ∈ (chartAt HC a).target → chartExterior p hp a (coordinateNativeOne p hp A) x u v = 0 := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  intro hx
  unfold chartExterior
  rw [(chartOne_coordinateNativeOne_eventually_const p hp a A x hx).fderiv_eq]
  simp

theorem fiberAngularForm_flat_in_actual_charts (p : ℝ) (hp : 0 < p) (a : Total p)
    (x u v : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    x ∈ (chartAt HC a).target → chartExterior p hp a (fiberAngularForm p hp) x u v = 0 :=
  coordinateNativeOne_flat_in_actual_charts p hp a fiberCovector x u v

theorem inverseWinding_pullback_flat_in_actual_charts (p : ℝ) (hp : 0 < p) (k l : ℤ) (a : Total p)
    (x u v : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
    x ∈ (chartAt HC a).target → chartExterior p hp a (inverseWindingGlobalPullback p hp k l) x u v = 0 := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IT 1 (Total p) := actualNativeTotal_C1 p hp
  rw [inverseWinding_global_angular_identity]
  exact coordinateNativeOne_flat_in_actual_charts p hp a _ x u v

#print axioms nativeAngular_chart_overlap_translation
#print axioms nativeAngular_tangent_transition_identity
#print axioms coordinateOneField_smooth
#print axioms fiberAngularForm
#print axioms fiberAngularForm_value_on_native_vertical_unit
#print axioms inverseWinding_global_angular_identity
#print axioms fiberAngularForm_flat_in_actual_charts
#print axioms inverseWinding_pullback_flat_in_actual_charts
end CannasHarness.Chapter25ActualTorusGlobalAngularForm
