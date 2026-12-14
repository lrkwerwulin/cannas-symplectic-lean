import CannasHarness.Chapter30MarkedActualPicardClosedClockJet
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Actual linear variational Picard iteration in the real Banach
space of continuous linear endomorphisms. A small genuine continuous
coefficient provides a native operator solution and evaluation ODE;
there is no identification with a nonlinear initial-point derivative
in this file. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T" => (Set.prod (univ : Set EndX) I)

def markedVariationalField (A : ℝ → EndX) (z : EndX × ℝ) : EndX :=
  (A z.2).comp (IdX+z.1)

theorem marked_variational_window {A : ℝ → EndX} (hA : ContinuousOn A I)
    (hSmall : ∀ t ∈ I, ‖A t‖ ≤ (1/8:ℝ)) :
    MarkedPicardBallWindow (markedVariationalField A) T 0 1 := by
  have hπ : MapsTo (Prod.snd : EndX × ℝ → ℝ) T I := fun _ h => h.2
  have hA' : ContinuousOn (fun z : EndX × ℝ => A z.2) T :=
    hA.comp continuous_snd.continuousOn hπ
  have hZ : Continuous (fun z : EndX × ℝ => IdX+z.1) := continuous_const.add continuous_fst
  have hF : ContinuousOn (markedVariationalField A) T := hA'.clm_comp hZ.continuousOn
  refine ⟨by norm_num,Set.prod_mono (subset_univ _) Subset.rfl,hF,?_,?_⟩
  · intro Z hZ t ht
    have hZ' : ‖Z‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hZ
    have hBound : ‖IdX+Z‖ ≤ 2 :=
      (norm_add_le IdX Z).trans (by linarith only [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X),hZ'])
    change ‖(A t).comp (IdX+Z)‖ ≤ (1:ℝ)/4
    calc
      _ ≤ ‖A t‖*‖IdX+Z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1/8:ℝ)*2 :=
        mul_le_mul (hSmall t ht) hBound (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · intro t ht Z _ W _
    change ‖(A t).comp (IdX+Z)-(A t).comp (IdX+W)‖ ≤ (1/4:ℝ)*‖Z-W‖
    rw [← ContinuousLinearMap.comp_sub,add_sub_add_left_eq_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hSmall t ht).trans (by norm_num)) (norm_nonneg _))

def markedVariationalOperator (A : ℝ → EndX) (t : ℝ) : EndX :=
  IdX+markedPicardLimit (markedVariationalField A) 0 t

/-- The literal operator-valued initial condition and variational ODE.
No external operator curve or parameter regularity is assumed. -/
structure MarkedNativeVariationalCurve (A : ℝ → EndX) : Prop where
  initial : markedVariationalOperator A 0 = IdX
  ode : ∀ t ∈ I, HasDerivWithinAt (markedVariationalOperator A)
    ((A t).comp (markedVariationalOperator A t)) I t
  deviation : ∀ t ∈ I, ‖markedVariationalOperator A t-IdX‖ ≤ t*(1/4)

variable [CompleteSpace X]

theorem marked_native_variational_curve {A : ℝ → EndX} (hA : ContinuousOn A I)
    (hSmall : ∀ t ∈ I, ‖A t‖ ≤ (1/8:ℝ)) :
    MarkedNativeVariationalCurve A := by
  let W := marked_variational_window hA hSmall
  let Z := markedPicardLimit (markedVariationalField A) 0
  have h0 : (0:EndX) ∈ Metric.closedBall 0 ((1:ℝ)/2) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨hZ0,hPath,hSol⟩ := W.limit_solves_unit h0
  have hFix := W.limit_integral_fixed_point h0
  refine ⟨?_,?_,?_⟩
  · change IdX+Z 0 = IdX
    change Z 0 = 0 at hZ0
    rw [hZ0,add_zero]
  · intro t ht
    have hD : HasDerivWithinAt Z ((A t).comp (IdX+Z t)) I t := hSol t ht
    exact hD.const_add IdX
  · intro t ht
    have h := W.update_displacement hPath (0:EndX) ht
    rw [← hFix ht,sub_zero] at h
    change ‖IdX+Z t-IdX‖ ≤ t*(1/4)
    rw [add_sub_cancel_left]
    exact h

omit [CompleteSpace X] in
theorem MarkedNativeVariationalCurve.eval_ode {A : ℝ → EndX} (H : MarkedNativeVariationalCurve A)
    (v : X) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u => markedVariationalOperator A u v)
      (A t (markedVariationalOperator A t v)) I t := by
  let E : EndX →L[ℝ] X := ContinuousLinearMap.apply ℝ X v
  have hE : HasFDerivAt E E (markedVariationalOperator A t) := E.hasFDerivAt
  exact hE.comp_hasDerivWithinAt t (H.ode t ht)

end Cannas.ActualCoisotropicAffine
