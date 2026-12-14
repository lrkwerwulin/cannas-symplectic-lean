import CannasHarness.Chapter25ActualTorusWindingGauge
import CannasHarness.Chapter23ActualAddCircleAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Genuine native small-window product charts on the actual circle bundle
over the actual torus. The winding maps and inverses are smooth on this
quotient atlas; chart derivatives give the actual fiber-covector transport. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter25ActualTorusWindingNative
open Chapter25ActualTorusWindingGauge
open Smooth.Chapter23NativeAddCircleAtlas

local notation "HC" => (ModelProd ℝ (ModelProd ℝ ℝ))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IC" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))

theorem actualNativeTotal_isManifold (p : ℝ) (hp : 0 < p) :
    letI := actualAddCircleChartedSpace p hp
    IsManifold IC ∞ (Total p) := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold 𝓘(ℝ,ℝ) ∞ (AddCircle p) := actualAddCircle_isManifold p hp
  infer_instance

private def totalClassHom (p : ℝ) : CoverTotal →+ Total p where
  toFun := totalClass p
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem totalClass_sub (p : ℝ) (x y : CoverTotal) :
    totalClass p (x-y) = totalClass p x-totalClass p y :=
  map_sub (totalClassHom p) x y

private theorem totalClass_add (p : ℝ) (x y : CoverTotal) :
    totalClass p (x+y) = totalClass p x+totalClass p y :=
  map_add (totalClassHom p) x y

/-- Projection from the actual preferred product chart uses the literal real
quotient on each coordinate. This statement does not assert a global inverse. -/
theorem nativeChartInverse_is_totalClass (p : ℝ) (hp : 0 < p) (z : Total p) (y : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    (chartAt HC z).symm y = totalClass p y := rfl

theorem nativeExtChartInverse_is_totalClass (p : ℝ) (hp : 0 < p) (z : Total p) (y : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    (extChartAt IC z).symm y = totalClass p y := rfl

private theorem class_of_chart_point (p : ℝ) (hp : 0 < p) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    totalClass p (chartAt HC z z) = z := by
  letI := actualAddCircleChartedSpace p hp
  rw [← nativeChartInverse_is_totalClass p hp z (chartAt HC z z)]
  exact (chartAt HC z).left_inv (mem_chart_source HC z)

/-- The actual chart expression of a map with a literal linear lift is
locally that lift plus a fixed element of the actual deck kernel.
The output window is open, so the shifted lift really lies inside it locally. -/
theorem actual_chart_eventually_affine (p : ℝ) (hp : 0 < p)
    (f : Total p → Total p) (L : CoverTotal →L[ℝ] CoverTotal)
    (hLift : ∀ y, f (totalClass p y) = totalClass p (L y)) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    ∃ d : CoverTotal, totalClass p d = 0 ∧
      writtenInExtChartAt IC IC z f =ᶠ[𝓝 (extChartAt IC z z)] (fun y ↦ L y+d) := by
  letI := actualAddCircleChartedSpace p hp
  let e := chartAt HC z
  let e' := chartAt HC (f z)
  let u : CoverTotal := e z
  let v : CoverTotal := e' (f z)
  let d := v-L u
  have hu : totalClass p u = z := class_of_chart_point p hp z
  have hv : totalClass p v = f z := class_of_chart_point p hp (f z)
  have hd : totalClass p d = 0 := by
    change totalClass p (v-L u) = 0
    rw [totalClass_sub,hv,← hLift u,hu,sub_self]
  refine ⟨d,hd,?_⟩
  have hvT : v ∈ e'.target := e'.map_source (mem_chart_source HC (f z))
  have hmap : ContinuousAt (fun y : CoverTotal ↦ L y+d) u := L.continuous.continuousAt.add continuousAt_const
  have hcenter : L u+d = v := by
    change L u+(v-L u) = v
    rw [add_comm,sub_add_cancel]
  have htarget : e'.target ∈ 𝓝 (L u+d) := by
    rw [hcenter]
    exact e'.open_target.mem_nhds hvT
  have hnear : ∀ᶠ y in 𝓝 u, L y+d ∈ e'.target := hmap htarget
  change writtenInExtChartAt IC IC z f =ᶠ[𝓝 u] (fun y ↦ L y+d)
  filter_upwards [hnear] with y hy
  change e' (f (totalClass p y)) = L y+d
  rw [hLift y]
  have heq : totalClass p (L y+d) = totalClass p (L y) := by
    rw [totalClass_add,hd,add_zero]
  rw [← heq,← nativeChartInverse_is_totalClass p hp (f z) (L y+d)]
  exact e'.right_inv hy

private theorem inverseHasLift (p : ℝ) (k l : ℤ) (y : CoverTotal) :
    (windingGaugeHomeomorph p k l).symm (totalClass p y) =
      totalClass p (inverseLiftDerivative k l y) :=
  windingGauge_inverse_on_actual_coordinates p k l y

theorem actualWindingGauge_inverse_nativeSmooth (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiff IC IC ∞ ((windingGaugeHomeomorph p k l).symm : Total p → Total p) := by
  letI := actualAddCircleChartedSpace p hp
  intro z
  obtain ⟨d,_,hd⟩ := actual_chart_eventually_affine p hp
    ((windingGaugeHomeomorph p k l).symm : Total p → Total p)
    (inverseLiftDerivative k l) (inverseHasLift p k l) z
  refine contMDiffAt_iff.mpr ⟨(windingGaugeHomeomorph p k l).symm.continuous.continuousAt,?_⟩
  have hC : ContDiff ℝ ∞ (fun y : CoverTotal ↦ inverseLiftDerivative k l y+d) :=
    (inverseLiftDerivative k l).contDiff.add contDiff_const
  exact (hC.contDiffAt.congr_of_eventuallyEq hd).contDiffWithinAt

theorem actualWindingGauge_equals_inverse_negative (p : ℝ) (k l : ℤ) :
    ((windingGaugeHomeomorph p k l) : Total p → Total p) =
      ((windingGaugeHomeomorph p (-k) (-l)).symm : Total p → Total p) := by
  funext z
  apply Prod.ext
  · change z.1+windingGauge p k l z.2 = z.1-windingGauge p (-k) (-l) z.2
    simp [windingGauge,sub_eq_add_neg,add_comm]
  · rfl

theorem actualWindingGauge_nativeSmooth (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiff IC IC ∞ ((windingGaugeHomeomorph p k l) : Total p → Total p) := by
  letI := actualAddCircleChartedSpace p hp
  rw [actualWindingGauge_equals_inverse_negative]
  exact actualWindingGauge_inverse_nativeSmooth p hp (-k) (-l)

def actualWindingGaugeDiffeomorph (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    letI := actualAddCircleChartedSpace p hp
    Diffeomorph IC IC (Total p) (Total p) ∞ := by
  letI := actualAddCircleChartedSpace p hp
  exact ⟨(windingGaugeHomeomorph p k l).toEquiv,
    actualWindingGauge_nativeSmooth p hp k l, actualWindingGauge_inverse_nativeSmooth p hp k l⟩

/-- The actual manifold derivative on the quotient product atlas agrees
with the linear shear, because deck changes in the written coordinates
are translations, not because a global real angle was chosen. -/
theorem actualWindingGauge_inverse_mfderiv (p : ℝ) (hp : 0 < p) (k l : ℤ) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    mfderiv IC IC ((windingGaugeHomeomorph p k l).symm : Total p → Total p) z =
      inverseLiftDerivative k l := by
  letI := actualAddCircleChartedSpace p hp
  let f := ((windingGaugeHomeomorph p k l).symm : Total p → Total p)
  have hf : MDifferentiableAt IC IC f z :=
    (actualWindingGauge_inverse_nativeSmooth p hp k l z).mdifferentiableAt (by simp)
  obtain ⟨d,_,hd⟩ := actual_chart_eventually_affine p hp f (inverseLiftDerivative k l)
    (inverseHasLift p k l) z
  change mfderiv IC IC f z = _
  have hRange : Set.range IC = (Set.univ : Set CoverTotal) := by
    simp [modelWithCornersSelf_coe]
  rw [mfderiv,if_pos hf,hRange,fderivWithin_univ,hd.fderiv_eq]
  exact ((inverseLiftDerivative k l).hasFDerivAt.add_const d).fderiv

/-- Canonical coordinate covectors on the same literal native product model,
regarded on the tangent space at each original quotient point. -/
def nativeDt (p : ℝ) (hp : 0 < p) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    TangentSpace IC z →L[ℝ] ℝ := fiberCovector

def nativeDx (p : ℝ) (hp : 0 < p) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    TangentSpace IC z →L[ℝ] ℝ := baseXCovector

def nativeDy (p : ℝ) (hp : 0 < p) (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    TangentSpace IC z →L[ℝ] ℝ := baseYCovector

/-- Genuine chartwise transport on the quotient tangent spaces: the
inverse gauge pulls the native fiber covector back to dt-k dx-l dy. -/
theorem actual_native_inverseGauge_covector_pullback (p : ℝ) (hp : 0 < p) (k l : ℤ)
    (z : Total p) :
    letI := actualAddCircleChartedSpace p hp
    (nativeDt p hp ((windingGaugeHomeomorph p k l).symm z)).comp
      (mfderiv IC IC ((windingGaugeHomeomorph p k l).symm : Total p → Total p) z) =
      nativeDt p hp z-((k : ℝ) • nativeDx p hp z+(l : ℝ) • nativeDy p hp z) := by
  letI := actualAddCircleChartedSpace p hp
  rw [actualWindingGauge_inverse_mfderiv p hp k l z]
  rfl

#print axioms actualNativeTotal_isManifold
#print axioms nativeChartInverse_is_totalClass
#print axioms actual_chart_eventually_affine
#print axioms actualWindingGauge_nativeSmooth
#print axioms actualWindingGauge_inverse_nativeSmooth
#print axioms actualWindingGaugeDiffeomorph
#print axioms actualWindingGauge_inverse_mfderiv
#print axioms actual_native_inverseGauge_covector_pullback
end CannasHarness.Chapter25ActualTorusWindingNative
