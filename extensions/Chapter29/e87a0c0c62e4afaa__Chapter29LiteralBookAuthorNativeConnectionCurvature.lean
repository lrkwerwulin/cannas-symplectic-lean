import CannasHarness.Chapter29LiteralBookAuthorNativeConnection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection

local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem bookAuthorConnectionChart_fderiv_eval (b k : Bool) (x u v : BookAuthorLevelModel) :
    fderiv ℝ (bookAuthorConnectionChart b k) x u v =
      bookAuthorAmbientConnection (bookLevelAmbientParameter b k x)
        (fderiv ℝ (fderiv ℝ (bookLevelAmbientParameter b k)) x u v) +
      bookAuthorAmbientConnection (fderiv ℝ (bookLevelAmbientParameter b k) x u)
        (fderiv ℝ (bookLevelAmbientParameter b k) x v) := by
  let P := bookLevelAmbientParameter b k
  have hp : ContDiff ℝ ∞ P := bookLevelAmbientParameter_contDiff b k
  have hd := (hp.differentiable (by simp) x).hasFDerivAt
  have hdd := ((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have ha := (bookAuthorAmbientConnection.hasFDerivAt (x := P x)).comp x hd
  have hh := (ha.clm_comp hdd).fderiv
  change fderiv ℝ (fun y => (bookAuthorAmbientConnection (P y)).comp (fderiv ℝ P y)) x u v =
    bookAuthorAmbientConnection (P x) (fderiv ℝ (fderiv ℝ P) x u v) +
    bookAuthorAmbientConnection (fderiv ℝ P x u) (fderiv ℝ P x v)
  exact congrArg (fun L : BookAuthorLevelModel →L[ℝ] (BookAuthorLevelModel →L[ℝ] ℝ) => L u v) hh

/-- The exterior derivative in a literal total-space chart is the true
antisymmetrized derivative of the smooth local covector coefficients. -/
def bookAuthorConnectionExteriorChart (b k : Bool) (x u v : BookAuthorLevelModel) : ℝ :=
  fderiv ℝ (bookAuthorConnectionChart b k) x u v -
    fderiv ℝ (bookAuthorConnectionChart b k) x v u

/-- Actual cancellation of the second derivatives of the embedding
parameter; no exterior derivative or curvature identity is assumed. -/
theorem bookAuthorConnectionExteriorChart_eq_ambient (b k : Bool) (x u v : BookAuthorLevelModel) :
    bookAuthorConnectionExteriorChart b k x u v =
      (1/2 : ℝ) * bookAuthorAmbientArea
        (fderiv ℝ (bookLevelAmbientParameter b k) x u) (fderiv ℝ (bookLevelAmbientParameter b k) x v) := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hS := (bookLevelAmbientParameter_contDiff b k).contDiffAt.isSymmSndFDerivAt
    (x := x) (by simpa only [minSmoothness_of_isRCLikeNormedField] using h2)
  unfold bookAuthorConnectionExteriorChart
  rw [bookAuthorConnectionChart_fderiv_eval,bookAuthorConnectionChart_fderiv_eval,hS.eq u v,
    add_sub_add_left_eq_sub]
  exact bookAuthorAmbientConnection_skew _ _

def bookAuthorNativeBasicCurvature : BookSphereNativeTwoForm :=
  fun p => (1/2 : ℝ) • bookSphereNativeAuthorArea p

theorem bookAuthorNativeBasicCurvature_smooth (b : Bool) :
    ContDiff ℝ ∞ (bookSphereNativeAreaPullback bookAuthorNativeBasicCurvature b) := by
  have h : bookSphereNativeAreaPullback bookAuthorNativeBasicCurvature b =
      fun x => (1/2 : ℝ) • bookSphereNativeAreaPullback bookSphereNativeAuthorArea b x := by
    funext x
    ext v
    rfl
  rw [h]
  exact (bookSphereNativeAuthorArea_smooth b).const_smul (1/2 : ℝ)

abbrev BookAuthorNativeLevelTwoForm :=
  ∀ w : BookAuthorIntervalLevel, (TangentSpace IZ w) [⋀^Fin 2]→L[ℝ] ℝ

def bookAuthorPullbackSphereTwoForm (σ : BookSphereNativeTwoForm) : BookAuthorNativeLevelTwoForm :=
  fun w => (σ (bookAuthorNativeProjection w)).compContinuousLinearMap
    (mfderiv IZ IS bookAuthorNativeProjection w)

/-- This native global tensor is verified below to be the exterior derivative,
rather than identified with it by definition or by assumed naturality. -/
def bookAuthorNativeConnectionCurvature : BookAuthorNativeLevelTwoForm :=
  bookAuthorPullbackSphereTwoForm bookAuthorNativeBasicCurvature

theorem bookAuthorNativeConnectionCurvature_ambient (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature w ![u,v] =
      (1/2 : ℝ) * bookAuthorAmbientArea (bookLevelInclusionJet w u) (bookLevelInclusionJet w v) := by
  change (1/2 : ℝ) * bookSphereNativeAuthorArea (bookAuthorNativeProjection w)
    (mfderiv IZ IS bookAuthorNativeProjection w ∘ ![u,v]) = _
  rw [show (mfderiv IZ IS bookAuthorNativeProjection w ∘ ![u,v]) =
      ![mfderiv IZ IS bookAuthorNativeProjection w u,mfderiv IZ IS bookAuthorNativeProjection w v] from by
    ext i
    fin_cases i <;> rfl]
  rw [bookAuthorNativeProjection_pullback]

/-- On the genuine target of every original phase×ratio chart the true
exterior derivative is the native pullback of the same global curvature. -/
theorem bookAuthorConnectionExteriorChart_eq_native (b k : Bool) (x u v : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    bookAuthorConnectionExteriorChart b k x u v =
      bookAuthorNativeConnectionCurvature ((bookLevelActualChart b k).symm x)
        ![mfderiv IZ IZ (bookLevelActualChart b k).symm x u,mfderiv IZ IZ (bookLevelActualChart b k).symm x v] := by
  rw [bookAuthorConnectionExteriorChart_eq_ambient,bookAuthorNativeConnectionCurvature_ambient,
    ← bookAuthorLevelActualInverseChart_inclusion_jet b k x hx]
  rfl

theorem bookAuthorConnectionExteriorChart_eq_actual_projection (b k : Bool) (x u v : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    bookAuthorConnectionExteriorChart b k x u v =
      bookAuthorNativeBasicCurvature (bookAuthorNativeProjection ((bookLevelActualChart b k).symm x))
        ![mfderiv IZ IS (bookAuthorNativeProjection ∘ (bookLevelActualChart b k).symm) x u,
          mfderiv IZ IS (bookAuthorNativeProjection ∘ (bookLevelActualChart b k).symm) x v] := by
  let e := bookLevelActualChart b k
  have hi : MDifferentiableAt IZ IZ e.symm x :=
    mdifferentiableAt_atlas_symm (bookLevelActualChart_mem_atlas b k) hx
  have hp := (bookAuthorNativeProjection_contMDiff.mdifferentiable (by simp) (e.symm x)).hasMFDerivAt
  rw [bookAuthorConnectionExteriorChart_eq_native b k x u v hx,(hp.comp x hi.hasMFDerivAt).mfderiv]
  change bookAuthorNativeBasicCurvature (bookAuthorNativeProjection (e.symm x))
    (mfderiv IZ IS bookAuthorNativeProjection (e.symm x) ∘
      ![mfderiv IZ IZ e.symm x u,mfderiv IZ IZ e.symm x v]) = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The exterior derivative here really differentiates the chart
coefficient made from the original native field and inverse-chart
differential; the ambient extension was only a local calculation. -/
theorem bookAuthorNativeConnection_chart_exterior_derivative (b k : Bool) (x u v : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    let e := bookLevelActualChart b k
    let F : BookAuthorLevelModel → BookAuthorLevelModel →L[ℝ] ℝ :=
      fun y => (bookAuthorNativeConnection (e.symm y)).comp (mfderiv IZ IZ e.symm y)
    fderiv ℝ F x u v - fderiv ℝ F x v u =
      (1/2 : ℝ) * bookSphereNativeAuthorArea (bookAuthorNativeProjection (e.symm x))
        ![mfderiv IZ IS (bookAuthorNativeProjection ∘ e.symm) x u,
          mfderiv IZ IS (bookAuthorNativeProjection ∘ e.symm) x v] := by
  intro e F
  have hF : F =ᶠ[𝓝 x] bookAuthorConnectionChart b k := by
    filter_upwards [(bookLevelActualChart b k).open_target.mem_nhds hx] with y hy
    exact bookAuthorConnectionChart_actual b k y hy
  rw [hF.fderiv_eq (𝕜 := ℝ)]
  exact bookAuthorConnectionExteriorChart_eq_actual_projection b k x u v hx

theorem bookAuthorNativeConnectionCurvature_horizontal (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature w ![bookAuthorIntrinsicDiagonalGenerator w,v] = 0 := by
  have hz : mfderiv IZ IS bookAuthorNativeProjection w (bookAuthorIntrinsicDiagonalGenerator w) = 0 :=
    (bookAuthorNativeProjection_kernel_iff_intrinsic_action w _).mpr ⟨1,(one_smul _ _).symm⟩
  change bookAuthorNativeBasicCurvature (bookAuthorNativeProjection w)
    (mfderiv IZ IS bookAuthorNativeProjection w ∘ ![bookAuthorIntrinsicDiagonalGenerator w,v]) = 0
  apply ContinuousAlternatingMap.map_coord_zero _ (i := (0 : Fin 2))
  exact hz

theorem bookAuthorNativeConnectionCurvature_fixed_phase_invariant (a : BookUnitPhase)
    (w : BookAuthorIntervalLevel) (u v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature (bookAuthorNativeDiagonalAct a w)
      ![mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w u,
        mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v] = bookAuthorNativeConnectionCurvature w ![u,v] := by
  have he : bookAuthorNativeProjection ∘ bookAuthorNativeDiagonalAct a = bookAuthorNativeProjection :=
    funext (bookAuthorNativeDiagonalAct_over_sphere a)
  have h := (((bookAuthorNativeProjection_contMDiff.mdifferentiable (by simp)
    (bookAuthorNativeDiagonalAct a w)).hasMFDerivAt).comp w
    ((bookAuthorNativeDiagonalAct_fixed_contMDiff a).mdifferentiable (by simp) w).hasMFDerivAt).mfderiv
  rw [he] at h
  change bookAuthorNativeBasicCurvature (bookAuthorNativeProjection (bookAuthorNativeDiagonalAct a w))
    (mfderiv IZ IS bookAuthorNativeProjection (bookAuthorNativeDiagonalAct a w) ∘
      ![mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w u,
        mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v]) = _
  rw [bookAuthorNativeDiagonalAct_over_sphere a w]
  change _ = bookAuthorNativeBasicCurvature (bookAuthorNativeProjection w)
    (mfderiv IZ IS bookAuthorNativeProjection w ∘ ![u,v])
  rw [h]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The literal original projection is onto, with onto native jets;
its descended curvature is therefore unique even without smoothness
of a purported second answer. -/
theorem bookAuthorNativeBasicCurvature_unique (σ : BookSphereNativeTwoForm)
    (hσ : bookAuthorPullbackSphereTwoForm σ = bookAuthorNativeConnectionCurvature) :
    σ = bookAuthorNativeBasicCurvature := by
  funext p
  obtain ⟨q,hq⟩ := bookAuthorDiagonalSphereHomeomorph.surjective p
  obtain ⟨w,rfl⟩ := Quotient.exists_rep q
  change bookAuthorNativeProjection w = p at hq
  subst p
  have hw := congrFun hσ w
  change (σ (bookAuthorNativeProjection w)).compContinuousLinearMap
    (mfderiv IZ IS bookAuthorNativeProjection w) =
    (bookAuthorNativeBasicCurvature (bookAuthorNativeProjection w)).compContinuousLinearMap
      (mfderiv IZ IS bookAuthorNativeProjection w) at hw
  ext v
  choose a ha using fun i : Fin 2 => bookAuthorNativeProjection_mfderiv_surjective w (v i)
  have H := congrArg (fun T => (T : (TangentSpace IZ w) [⋀^Fin 2]→L[ℝ] ℝ) a) hw
  change σ (bookAuthorNativeProjection w) (mfderiv IZ IS bookAuthorNativeProjection w ∘ a) =
    bookAuthorNativeBasicCurvature (bookAuthorNativeProjection w)
      (mfderiv IZ IS bookAuthorNativeProjection w ∘ a) at H
  rw [show mfderiv IZ IS bookAuthorNativeProjection w ∘ a = v from funext ha] at H
  exact H

#print axioms bookAuthorConnectionChart_fderiv_eval
#print axioms bookAuthorConnectionExteriorChart_eq_ambient
#print axioms bookAuthorNativeBasicCurvature
#print axioms bookAuthorNativeBasicCurvature_smooth
#print axioms bookAuthorNativeConnectionCurvature
#print axioms bookAuthorNativeConnectionCurvature_ambient
#print axioms bookAuthorConnectionExteriorChart_eq_native
#print axioms bookAuthorConnectionExteriorChart_eq_actual_projection
#print axioms bookAuthorNativeConnection_chart_exterior_derivative
#print axioms bookAuthorNativeConnectionCurvature_horizontal
#print axioms bookAuthorNativeConnectionCurvature_fixed_phase_invariant
#print axioms bookAuthorNativeBasicCurvature_unique
end CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
