import CannasHarness.Chapter16ActualHW12CP1AffineFSCoordinate
import CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

/-! Literal chart tensor component of Homework 12(7). The outward
form is built from the actual Cartesian inclusion and actual
native manifold derivative on the same round unit sphere. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch16HW12Sphere
open Ch16HW12Log
open Chapter29LiteralBookCylinderSphere
open Chapter29LiteralBookRoundSphereNorthChart
open Chapter29LiteralBookRoundSphereNativeAtlas
open Chapter29LiteralBookAuthorSphereFullArea
open Chapter29LiteralBookSphereOutwardArea
open Chapter29LiteralBookRoundSphereNativeArea
open Chapter29LiteralBookSphereRoundAreaComparison

local notation "B" => BookCartesian3
local notation "Q" => BookRoundSphere
local notation "I" => 𝓘(ℝ,ℂ)
local notation "IB" => 𝓘(ℝ,B)
local notation "V" => HW12ChartCoord 0

local instance : ChartedSpace ℂ Q := bookRoundSphereChartedSpace
local instance : IsManifold I ∞ Q := bookRoundSphere_real_isManifold

/-- The continuous alternating ambient scalar triple product, with
position in the first slot and the two Cartesian tangent vectors in
the remaining slots, so that the sphere orientation is outward. -/
def hw12OutwardCartesianAlt (p : B) : B [⋀^Fin 2]→L[ℝ] ℝ where
  toFun w := bookOutwardCartesianArea p (w 0) (w 1)
  map_update_add' w i u v := by
    fin_cases i <;> simp [bookOutwardCartesianArea] <;> ring
  map_update_smul' w i r u := by
    fin_cases i <;> simp [bookOutwardCartesianArea,smul_eq_mul] <;> ring
  map_eq_zero_of_eq' w i j he hn := by
    fin_cases i <;> fin_cases j <;> simp_all [bookOutwardCartesianArea] <;> ring
  cont := by
    unfold bookOutwardCartesianArea
    fun_prop

/-- The standard outward form through the true inclusion of the
literal Euclidean unit sphere with its original native charts. It is
not defined as a scalar multiple of the Delzant author's reduced form. -/
def hw12ActualRoundStandardArea : BookSphereNativeTwoForm :=
  fun p => (hw12OutwardCartesianAlt (bookSphereCartesian p)).compContinuousLinearMap
    (mfderiv I IB bookSphereCartesian p)

theorem hw12ActualRoundStandardArea_eval (p : Q) (u v : TangentSpace I p) :
    hw12ActualRoundStandardArea p ![u,v] =
      bookOutwardCartesianArea (bookSphereCartesian p)
        (mfderiv I IB bookSphereCartesian p u) (mfderiv I IB bookSphereCartesian p v) := rfl

/-- The only affine coordinate, as a real continuous linear map from
the ordinary complex plane, with no conjugation or rescaling. -/
def hw12CP1Line : ℂ →L[ℝ] V :=
  ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℂ)

theorem hw12CP1Line_den (z : ℂ) :
    hw12CP1den (hw12CP1Line z) = bookRoundSphereDenominator z := by
  change z.re^2 + z.im^2 + 1 = 1 + Complex.normSq z
  rw [Complex.normSq_apply]
  ring

theorem hw12CP1Line_FS_eval (z u v : ℂ) :
    ((hw12ActualAmbientFS (hw12CP1Line z)).compContinuousLinearMap hw12CP1Line) ![u,v] =
      bookAuthorPlaneArea u v / (bookRoundSphereDenominator z)^2 := by
  have he : (hw12CP1Line ∘ ![u,v]) = ![hw12CP1Line u,hw12CP1Line v] := by
    funext k
    fin_cases k <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,he,hw12CP1FS_eval,
    hw12CP1Line_den,bookAuthorPlaneArea_dxdy]
  rfl

theorem hw12SphereInverseChart_cartesian_chain (i : Bool) (z : ℂ) :
    (show ℂ →L[ℝ] B from
      (mfderiv I IB bookSphereCartesian ((bookSphereTwoCharts i).symm z)).comp
        (mfderiv I I (bookSphereTwoCharts i).symm z)) =
      fderiv ℝ (bookSphereChartCartesian i) z := by
  have hf := bookSphereInverseChart_mdifferentiableAt i z
  have hg := bookSphereCartesian_contMDiff.mdifferentiableAt
    (x := (bookSphereTwoCharts i).symm z) (by simp)
  have hc := mfderiv_comp z hg hf
  change mfderiv I IB (bookSphereChartCartesian i) z = _ at hc
  rw [mfderiv_eq_fderiv] at hc
  exact hc.symm

theorem hw12ActualRoundStandardArea_inverse_chart_pairs (i : Bool) (z u v : ℂ) :
    bookSphereNativeAreaPullback hw12ActualRoundStandardArea i z ![u,v] =
      4 * (bookAuthorPlaneArea u v / (bookRoundSphereDenominator z)^2) := by
  let D := (show ℂ →L[ℝ] B from
    (mfderiv I IB bookSphereCartesian ((bookSphereTwoCharts i).symm z)).comp
      (mfderiv I I (bookSphereTwoCharts i).symm z))
  change bookOutwardCartesianArea (bookSphereChartCartesian i z) (D u) (D v) = _
  rw [show D = fderiv ℝ (bookSphereChartCartesian i) z from hw12SphereInverseChart_cartesian_chain i z,
    bookSphereChart_actual_outward_area,← mul_assoc,← bookSphereInvScale_sq_matches_author,
    bookSphereInvScale,div_pow]
  norm_num
  ring

/-- Both real coordinate tensors coincide, via the exact genuine
native stereographic inverse derivative, at the original factor 1/4.
This includes the origin of each chart and thus both actual poles. -/
theorem hw12FS_actual_quarter_outward_on_both_stereographic_charts (i : Bool) (z : ℂ) :
    (hw12ActualAmbientFS (hw12CP1Line z)).compContinuousLinearMap hw12CP1Line =
      (1/4 : ℝ) • bookSphereNativeAreaPullback hw12ActualRoundStandardArea i z := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he : (![w 0,w 1] : Fin 2 → ℂ) = w := by
    funext k
    fin_cases k <;> rfl
  rw [← he,hw12CP1Line_FS_eval,ContinuousAlternatingMap.smul_apply,
    hw12ActualRoundStandardArea_inverse_chart_pairs,smul_eq_mul]
  ring

#print axioms hw12ActualRoundStandardArea_eval
#print axioms hw12CP1Line_den
#print axioms hw12CP1Line_FS_eval
#print axioms hw12SphereInverseChart_cartesian_chain
#print axioms hw12ActualRoundStandardArea_inverse_chart_pairs
#print axioms hw12FS_actual_quarter_outward_on_both_stereographic_charts
end CannasHarness.Ch16HW12Sphere
