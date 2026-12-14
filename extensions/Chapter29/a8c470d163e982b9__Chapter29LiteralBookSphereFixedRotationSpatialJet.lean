import CannasHarness.Chapter29LiteralBookSphereNativeRotationJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IRS" => ModelWithCorners.prod IR IS
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold

theorem bookSphereRealRotation_fixed_contMDiff (t : ℝ) :
    ContMDiff IS IS ∞ (bookSphereRealRotation t) := by
  have h : ContMDiff IS IRS ∞ (fun p : BookRoundSphere => (t,p)) :=
    contMDiff_const.prodMk contMDiff_id
  change ContMDiff IS IS ∞ (bookSphereRealRotationPair ∘ fun p : BookRoundSphere => (t,p))
  exact ContMDiff.comp (I := IS) (I' := IRS) (I'' := IS) bookSphereRealRotation_joint_smooth h

/-- The literal chosen chart does not change when only longitude is
rotated. This also applies where a pivot vanishes. -/
theorem bookSphereRealRotation_chartKind (t : ℝ) (p : BookRoundSphere) :
    bookSphereChartKind (bookSphereRealRotation t p) = bookSphereChartKind p := by
  classical
  simp only [bookSphereChartKind, bookSphereRealRotation_north_domain]

def bookSpherePoleRotationLinear (b : Bool) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (bookSpherePoleCharacter b t)

theorem bookSpherePoleRotationLinear_eval (b : Bool) (t : ℝ) (u : ℂ) :
    bookSpherePoleRotationLinear b t u = bookSpherePoleCharacter b t * u := rfl

/-- The true globally defined inverse sphere chart, followed by the
actual rotation and then the same chart, has this linear formula on
the entire coordinate plane. -/
theorem bookSphereRealRotation_written_chart (b : Bool) (t : ℝ) :
    (bookSphereTwoCharts b) ∘ bookSphereRealRotation t ∘ (bookSphereTwoCharts b).symm =
      (bookSpherePoleRotationLinear b t : ℂ → ℂ) := by
  funext z
  change (bookSphereTwoCharts b) (bookSphereRealRotation t ((bookSphereTwoCharts b).symm z)) =
    bookSpherePoleCharacter b t * z
  rw [bookSphereRealRotation_in_chart, (bookSphereTwoCharts b).right_inv
    (by rw [bookSphereTwoCharts_target]; exact mem_univ z)]

/-- Spatial native derivative of a fixed time map, not the previously
computed derivative in time. The sign of the character is the one
selected by the actual north or south chart of the physical sphere. -/
theorem bookSphereRealRotation_fixed_mfderiv (t : ℝ) (p : BookRoundSphere) :
    (mfderiv IS IS (bookSphereRealRotation t) p : ℂ →L[ℝ] ℂ) =
      bookSpherePoleRotationLinear (bookSphereChartKind p) t := by
  have hm : MDifferentiableAt IS IS (bookSphereRealRotation t) p :=
    (bookSphereRealRotation_fixed_contMDiff t).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hm]
  simp only [writtenInExtChartAt, extChartAt_coe,
    extChartAt_coe_symm, bookSphereActualChartAt, bookSphereRealRotation_chartKind,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id,
    range_id, fderivWithin_univ, bookSphereRealRotation_written_chart]
  exact (bookSpherePoleRotationLinear (bookSphereChartKind p) t).hasFDerivAt.fderiv

#print axioms bookSphereRealRotation_fixed_contMDiff
#print axioms bookSphereRealRotation_chartKind
#print axioms bookSpherePoleRotationLinear_eval
#print axioms bookSphereRealRotation_written_chart
#print axioms bookSphereRealRotation_fixed_mfderiv
end CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet
