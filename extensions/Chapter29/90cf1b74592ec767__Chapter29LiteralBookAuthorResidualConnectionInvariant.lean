import CannasHarness.Chapter29LiteralBookAuthorNativeConnection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorResidualConnectionInvariant
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection

local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The literal residual representative (1,u) is a real continuous
linear map on the actual ambient author coordinates. -/
def bookAuthorResidualRotationLinear (a : BookUnitPhase) : C2 →L[ℝ] C2 :=
  ContinuousLinearMap.pi (![bookAuthorSlot 0,a.val • bookAuthorSlot 1] : Fin 2 → C2 →L[ℝ] ℂ)

theorem bookAuthorResidualRotationLinear_eval (a : BookUnitPhase) (w : C2) :
    bookAuthorResidualRotationLinear a w 0 = w 0 ∧ bookAuthorResidualRotationLinear a w 1 = a.val*w 1 :=
  ⟨rfl,rfl⟩

theorem bookAuthorResidualRotation_val_eq_linear (a : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    (bookAuthorResidualRotation a w).val = bookAuthorResidualRotationLinear a w.val := by
  funext j
  fin_cases j <;> rfl

theorem bookAuthorResidualRotationLinear_connection (a : BookUnitPhase) (w v : C2) :
    bookAuthorAmbientConnection (bookAuthorResidualRotationLinear a w) (bookAuthorResidualRotationLinear a v) =
      bookAuthorAmbientConnection w v := by
  rw [bookAuthorAmbientConnection_eval,bookAuthorAmbientConnection_eval]
  change (1/4 : ℝ) *
      (bookAuthorPlaneArea (bookAuthorResidualRotationLinear a w 0) (bookAuthorResidualRotationLinear a v 0) +
        bookAuthorPlaneArea (bookAuthorResidualRotationLinear a w 1) (bookAuthorResidualRotationLinear a v 1)) = _
  change _ = (1/4 : ℝ)*(bookAuthorPlaneArea (w 0) (v 0) + bookAuthorPlaneArea (w 1) (v 1))
  rw [(bookAuthorResidualRotationLinear_eval a w).1,(bookAuthorResidualRotationLinear_eval a w).2,
    (bookAuthorResidualRotationLinear_eval a v).1,(bookAuthorResidualRotationLinear_eval a v).2,
    bookAuthorPlaneArea_scale,bookPhase_normSq,one_mul]

theorem bookAuthorResidualRotation_fixed_contMDiff (a : BookUnitPhase) :
    ContMDiff IZ IZ ∞ (bookAuthorResidualRotation a) := by
  let A := bookAuthorResidualRotationLinear a
  have ha : ContMDiff IW IW ∞ A := A.contDiff.contMDiff
  have H : ContMDiff IZ IW ∞ (A ∘ (Subtype.val : BookAuthorIntervalLevel → C2)) :=
    ha.comp bookAuthorLevel_inclusion_contMDiff
  intro w
  refine (bookAuthorLevel_corestrict_contMDiffAt IZ (bookAuthorResidualRotation a) w).mpr ?_
  rw [show (fun p : BookAuthorIntervalLevel => (bookAuthorResidualRotation a p).val) =
    A ∘ (Subtype.val : BookAuthorIntervalLevel → C2) from funext (bookAuthorResidualRotation_val_eq_linear a)]
  exact H.contMDiffAt

theorem bookAuthorResidualRotation_fixed_inclusion_jet (a : BookUnitPhase) (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookLevelInclusionJet (bookAuthorResidualRotation a w)
      (mfderiv IZ IZ (bookAuthorResidualRotation a) w v) =
        bookAuthorResidualRotationLinear a (bookLevelInclusionJet w v) := by
  let A := bookAuthorResidualRotationLinear a
  have hh := ((bookAuthorResidualRotation_fixed_contMDiff a).mdifferentiable (by simp) w).hasMFDerivAt
  have h₀ := ((bookLevelInclusion_hasMFDerivAt (bookAuthorResidualRotation a w)).comp w hh).mfderiv
  have h₁ := (A.hasFDerivAt.hasMFDerivAt.comp w (bookLevelInclusion_hasMFDerivAt w)).mfderiv
  rw [show (Subtype.val : BookAuthorIntervalLevel → C2) ∘ bookAuthorResidualRotation a =
    A ∘ (Subtype.val : BookAuthorIntervalLevel → C2) from funext (bookAuthorResidualRotation_val_eq_linear a)] at h₀
  exact congrArg (fun L : TangentSpace IZ w →L[ℝ] C2 => L v) (h₀.symm.trans h₁)

/-- The unchanged literal one-slot residual representative with
constant phase preserves the original native connection. -/
theorem bookAuthorResidualRotation_native_connection (a : BookUnitPhase) (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorResidualRotation a w)
      (mfderiv IZ IZ (bookAuthorResidualRotation a) w v) = bookAuthorNativeConnection w v := by
  simp only [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,bookAuthorResidualRotation_fixed_inclusion_jet,
    bookAuthorResidualRotation_val_eq_linear]
  exact bookAuthorResidualRotationLinear_connection a w.val (bookLevelInclusionJet w v)

#print axioms bookAuthorResidualRotationLinear_eval
#print axioms bookAuthorResidualRotation_val_eq_linear
#print axioms bookAuthorResidualRotationLinear_connection
#print axioms bookAuthorResidualRotation_fixed_contMDiff
#print axioms bookAuthorResidualRotation_fixed_inclusion_jet
#print axioms bookAuthorResidualRotation_native_connection
end CannasHarness.Chapter29LiteralBookAuthorResidualConnectionInvariant
