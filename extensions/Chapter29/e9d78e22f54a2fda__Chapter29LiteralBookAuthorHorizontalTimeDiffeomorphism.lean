import CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet
import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorHorizontalTimeDiffeomorphism
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
open CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IRZ" => ModelWithCorners.prod IR IZ
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem bookAuthorFullHorizontalAct_fixed_contMDiff (t : ℝ) :
    ContMDiff IZ IZ ∞ (bookAuthorFullHorizontalAct t) := by
  have h : ContMDiff IZ IRZ ∞ (fun w : BookAuthorIntervalLevel => (t,w)) :=
    contMDiff_const.prodMk contMDiff_id
  change ContMDiff IZ IZ ∞ ((fun x : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAct x.1 x.2) ∘
    fun w : BookAuthorIntervalLevel => (t,w))
  exact ContMDiff.comp (I := IZ) (I' := IRZ) (I'' := IZ) bookAuthorFullHorizontalAct_joint_contMDiff h

/-- Native diffeomorphism on the unchanged original zero level,
whose genuine inverse is the negative time map. -/
def bookAuthorFullHorizontalTimeDiffeomorph (t : ℝ) :
    BookAuthorIntervalLevel ≃ₘ⟮IZ,IZ⟯ BookAuthorIntervalLevel where
  toEquiv :=
    { toFun := bookAuthorFullHorizontalAct t
      invFun := bookAuthorFullHorizontalAct (-t)
      left_inv := fun w => by
        rw [← bookAuthorFullHorizontalAct_add, neg_add_cancel, bookAuthorFullHorizontalAct_zero]
      right_inv := fun w => by
        rw [← bookAuthorFullHorizontalAct_add, add_neg_cancel, bookAuthorFullHorizontalAct_zero] }
  contMDiff_toFun := bookAuthorFullHorizontalAct_fixed_contMDiff t
  contMDiff_invFun := bookAuthorFullHorizontalAct_fixed_contMDiff (-t)

theorem bookAuthorFullHorizontalTimeDiffeomorph_forward (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalTimeDiffeomorph t w = bookAuthorFullHorizontalAct t w := rfl

theorem bookAuthorFullHorizontalTimeDiffeomorph_inverse (t : ℝ) (w : BookAuthorIntervalLevel) :
    (bookAuthorFullHorizontalTimeDiffeomorph t).symm w = bookAuthorFullHorizontalAct (-t) w := rfl

/-- True differentials of the actual lift and projection commute on
the original native tangent spaces, including at both polar fibres. -/
theorem bookAuthorFullHorizontalAct_project_mfderiv (t : ℝ) (w : BookAuthorIntervalLevel) :
    (mfderiv IZ IS bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w)).comp
      (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w) =
    (mfderiv IS IS (bookSphereRealRotation t) (bookAuthorNativeProjection w)).comp
      (mfderiv IZ IS bookAuthorNativeProjection w) := by
  have hF : MDifferentiableAt IZ IZ (bookAuthorFullHorizontalAct t) w :=
    (bookAuthorFullHorizontalAct_fixed_contMDiff t).mdifferentiableAt (by simp)
  have hProjection : MDifferentiable IZ IS bookAuthorNativeProjection :=
    bookAuthorNativeProjection_contMDiff.mdifferentiable (by simp)
  have hR : MDifferentiableAt IS IS (bookSphereRealRotation t) (bookAuthorNativeProjection w) :=
    (bookSphereRealRotation_fixed_contMDiff t).mdifferentiableAt (by simp)
  have h₁ := ((hProjection _).hasMFDerivAt.comp w hF.hasMFDerivAt).mfderiv
  have h₂ := (hR.hasMFDerivAt.comp w (hProjection w).hasMFDerivAt).mfderiv
  have he : bookAuthorNativeProjection ∘ bookAuthorFullHorizontalAct t =
      bookSphereRealRotation t ∘ bookAuthorNativeProjection :=
    funext (bookAuthorFullHorizontalAct_project t)
  rw [he] at h₁
  exact h₁.symm.trans h₂

#print axioms bookAuthorFullHorizontalAct_fixed_contMDiff
#print axioms bookAuthorFullHorizontalTimeDiffeomorph
#print axioms bookAuthorFullHorizontalTimeDiffeomorph_forward
#print axioms bookAuthorFullHorizontalTimeDiffeomorph_inverse
#print axioms bookAuthorFullHorizontalAct_project_mfderiv
end CannasHarness.Chapter29LiteralBookAuthorHorizontalTimeDiffeomorphism
