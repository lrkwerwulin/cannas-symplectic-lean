import CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
import CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

/-- Actual native covector on the unchanged original zero level, using
the differential of the unchanged inclusion into author's w coordinates. -/
def bookAuthorNativeConnection (w : BookAuthorIntervalLevel) : TangentSpace IZ w →L[ℝ] ℝ :=
  (bookAuthorAmbientConnection w.val).comp (bookLevelInclusionJet w)

theorem bookAuthorNativeConnection_generator_one (w : BookAuthorIntervalLevel) :
    bookAuthorNativeConnection w (bookAuthorIntrinsicDiagonalGenerator w) = 1 := by
  rw [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,bookAuthorIntrinsicDiagonalGenerator_inclusion]
  exact bookAuthorAmbientConnection_vertical w

theorem bookAuthorLevelActualInverseChart_inclusion_jet (b k : Bool) (x : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    (bookLevelInclusionJet ((bookLevelActualChart b k).symm x)).comp
      (mfderiv IZ IZ (bookLevelActualChart b k).symm x) =
      fderiv ℝ (bookLevelAmbientParameter b k) x := by
  have hi : MDifferentiableAt IZ IZ (bookLevelActualChart b k).symm x :=
    mdifferentiableAt_atlas_symm (bookLevelActualChart_mem_atlas b k) hx
  have h := ((bookLevelInclusion_hasMFDerivAt ((bookLevelActualChart b k).symm x)).comp x
    hi.hasMFDerivAt).mfderiv
  have he : (Subtype.val : BookAuthorIntervalLevel → C2) ∘ (bookLevelActualChart b k).symm =
      bookLevelAmbientParameter b k :=
    funext (bookLevelActualChart_symm_val b k)
  rw [he] at h
  exact h.symm.trans (mfderiv_eq_fderiv (f := bookLevelAmbientParameter b k) (x := x))

def bookAuthorConnectionChart (b k : Bool) (x : BookAuthorLevelModel) : BookAuthorLevelModel →L[ℝ] ℝ :=
  (bookAuthorAmbientConnection (bookLevelAmbientParameter b k x)).comp
    (fderiv ℝ (bookLevelAmbientParameter b k) x)

theorem bookAuthorConnectionChart_actual (b k : Bool) (x : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    (bookAuthorNativeConnection ((bookLevelActualChart b k).symm x)).comp
      (mfderiv IZ IZ (bookLevelActualChart b k).symm x) = bookAuthorConnectionChart b k x := by
  rw [bookAuthorNativeConnection,ContinuousLinearMap.comp_assoc,
    bookAuthorLevelActualInverseChart_inclusion_jet b k x hx]
  rfl

theorem bookAuthorConnectionChart_contDiff (b k : Bool) :
    ContDiff ℝ ∞ (bookAuthorConnectionChart b k) :=
  (bookAuthorAmbientConnection.contDiff.comp (bookLevelAmbientParameter_contDiff b k)).clm_comp
    ((bookLevelAmbientParameter_contDiff b k).fderiv_right (by simp))

theorem bookAuthorNativeConnection_smooth_actual_atlas
    (e : OpenPartialHomeomorph BookAuthorIntervalLevel BookAuthorLevelModel)
    (he : e ∈ atlas BookAuthorLevelModel BookAuthorIntervalLevel) :
    ContDiffOn ℝ ∞ (fun x : BookAuthorLevelModel =>
      ((bookAuthorNativeConnection (e.symm x)).comp (mfderiv IZ IZ e.symm x) :
        BookAuthorLevelModel →L[ℝ] ℝ)) e.target := by
  change ∃ b k : Bool, e = bookLevelActualChart b k at he
  obtain ⟨b,k,rfl⟩ := he
  exact (bookAuthorConnectionChart_contDiff b k).contDiffOn.congr
    (fun x hx => bookAuthorConnectionChart_actual b k x hx)

theorem bookAuthorNativeDiagonalAct_fixed_contMDiff (a : BookUnitPhase) :
    ContMDiff IZ IZ ∞ (bookAuthorNativeDiagonalAct a) :=
  bookAuthorNativeDiagonalAct_joint_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

theorem bookAuthorNativeDiagonalAct_fixed_inclusion_jet (a : BookUnitPhase)
    (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    bookLevelInclusionJet (bookAuthorNativeDiagonalAct a w)
      (mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v) = a.val • bookLevelInclusionJet w v := by
  let L : C2 →L[ℝ] C2 := a.val • ContinuousLinearMap.id ℝ C2
  have hAct := ((bookAuthorNativeDiagonalAct_fixed_contMDiff a).mdifferentiable (by simp) w).hasMFDerivAt
  have hι := ((bookLevelInclusion_hasMFDerivAt (bookAuthorNativeDiagonalAct a w)).comp w hAct).mfderiv
  have hL := (L.hasFDerivAt (x := w.val)).hasMFDerivAt.comp w (bookLevelInclusion_hasMFDerivAt w)
  have hm : (Subtype.val : BookAuthorIntervalLevel → C2) ∘ bookAuthorNativeDiagonalAct a =
      L ∘ (Subtype.val : BookAuthorIntervalLevel → C2) := rfl
  rw [hm] at hι
  exact congrArg (fun K : TangentSpace IZ w →L[ℝ] C2 => K v) (hι.symm.trans hL.mfderiv)

theorem bookAuthorNativeConnection_fixed_phase_invariant (a : BookUnitPhase)
    (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorNativeDiagonalAct a w)
      (mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v) = bookAuthorNativeConnection w v := by
  simp only [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,
    bookAuthorNativeDiagonalAct_fixed_inclusion_jet]
  exact bookAuthorAmbientConnection_phase_invariant a w.val (bookLevelInclusionJet w v)

#print axioms bookAuthorNativeConnection
#print axioms bookAuthorNativeConnection_generator_one
#print axioms bookAuthorLevelActualInverseChart_inclusion_jet
#print axioms bookAuthorConnectionChart_actual
#print axioms bookAuthorConnectionChart_contDiff
#print axioms bookAuthorNativeConnection_smooth_actual_atlas
#print axioms bookAuthorNativeDiagonalAct_fixed_contMDiff
#print axioms bookAuthorNativeDiagonalAct_fixed_inclusion_jet
#print axioms bookAuthorNativeConnection_fixed_phase_invariant
end CannasHarness.Chapter29LiteralBookAuthorNativeConnection
