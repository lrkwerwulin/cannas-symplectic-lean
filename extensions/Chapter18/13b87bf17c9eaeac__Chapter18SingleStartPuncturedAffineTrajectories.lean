import CannasHarness.Chapter18SingleStartPuncturedHamiltonian

/-! Actual native signed-time trajectories, obtained by restricting
the explicit ambient affine paths to their true allowed portions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18SingleStartPunctured

open Ch18JointRegular Ch06ActualTimeFlow
local notation "Patch" => puncturedPhase
local notation "IP" => 𝓘(ℝ,Phase)
local notation "IR" => 𝓘(ℝ,ℝ)

def ambientPhaseLine (i : Index) (x : Patch) (t : ℝ) : Phase :=
  x.val + t • horizontal i

theorem ambientPhaseLine_smooth (i : Index) (x : Patch) :
    ContDiff ℝ ∞ (ambientPhaseLine i x) :=
  contDiff_const.add (timeLine (horizontal i)).contDiff

/-- The irrelevant values outside the open allowed set do not enter
the differential equation, and are not claimed as a continuation. -/
def phaseLineCurve (i : Index) (x : Patch) (t : ℝ) : Patch := by
  classical
  exact if h : ambientPhaseLine i x t ∈ puncturedPhase then ⟨ambientPhaseLine i x t,h⟩ else x

theorem phaseLineCurve_val (i : Index) (x : Patch) (t : ℝ)
    (ht : ambientPhaseLine i x t ∈ puncturedPhase) :
    (phaseLineCurve i x t).val = ambientPhaseLine i x t := by
  simp only [phaseLineCurve,dif_pos ht]

theorem phaseLineCurve_zero (i : Index) (x : Patch) : phaseLineCurve i x 0 = x := by
  have hz : ambientPhaseLine i x 0 ∈ puncturedPhase := by simp [ambientPhaseLine]
  exact Subtype.ext ((phaseLineCurve_val i x 0 hz).trans (by simp [ambientPhaseLine]))

theorem phaseLineCurve_original_ode (i : Index) (x : Patch) {t : ℝ}
    (ht : ambientPhaseLine i x t ∈ puncturedPhase) :
    HasMFDerivAt IR IP (phaseLineCurve i x) t
      (timeLine (D := Phase) ((actualPuncturedHamiltonian.field i).atPoint (phaseLineCurve i x t))) := by
  let D := timeLine (horizontal i)
  let g := phaseLineCurve i x
  let π : Patch → Phase := Subtype.val
  have hm : ContDiff ℝ ∞ (ambientPhaseLine i x) := ambientPhaseLine_smooth i x
  have hD : HasFDerivAt (ambientPhaseLine i x) D t := (D.hasFDerivAt.const_add x.val)
  have hO : IsOpen ((ambientPhaseLine i x) ⁻¹' (puncturedPhase : Set Phase)) :=
    puncturedPhase.isOpen.preimage hm.continuous
  have hEq : π ∘ g =ᶠ[𝓝 t] ambientPhaseLine i x := by
    filter_upwards [hO.mem_nhds ht] with s hs
    exact phaseLineCurve_val i x s hs
  have hs : ContMDiffAt IR IP ∞ g t :=
    (ContMDiffAt.subtypeVal_comp_iff puncturedPhase g t).mp
      (hm.contMDiff.contMDiffAt.congr_of_eventuallyEq hEq)
  have hπ : ContMDiff IP IP ∞ π := contMDiff_subtype_val
  have hc : (mfderiv IR IP (π ∘ g) t : ℝ →L[ℝ] Phase) =
    (mfderiv IP IP π (g t)).comp (mfderiv IR IP g t) :=
    mfderiv_comp t (hπ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hJ : (mfderiv IR IP (π ∘ g) t : ℝ →L[ℝ] Phase) = D :=
    (hD.hasMFDerivAt.congr_of_eventuallyEq hEq).mfderiv
  rw [hJ,show (mfderiv IP IP π (g t) : Phase→L[ℝ]Phase) =
    ContinuousLinearMap.id ℝ Phase from punctured_inclusion_mfderiv (g t)] at hc
  apply (hs.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
  exact hc.symm

theorem initial_line_avoids_deleted (i : Index) (t : ℝ) :
    ambientPhaseLine i initialPoint t ∈ puncturedPhase := by
  obtain ⟨j,hj⟩ : ∃ j : Index, j ≠ i := by
    fin_cases i
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  intro h
  have he := congrFun h j
  change (0:ℝ) + t*unitConfig i j = 1 at he
  rw [unitConfig_other hj,mul_zero,add_zero] at he
  exact zero_ne_one he

/-- Each individual original positive-sign Hamiltonian field has its
own complete integral curve through the same original regular point. -/
theorem both_original_fields_complete_at_initialPoint (i : Index) :
    ∃ γ : ℝ → Patch, γ 0 = initialPoint ∧
      IsMIntegralCurve (I := IP) γ (actualPuncturedHamiltonian.field i).atPoint := by
  refine ⟨phaseLineCurve i initialPoint,phaseLineCurve_zero i initialPoint,?_⟩
  intro t
  exact phaseLineCurve_original_ode i initialPoint (initial_line_avoids_deleted i t)

theorem initial_clocks_exact (i : Index) :
    actualPuncturedHamiltonian.domain i initialPoint = univ ∧
      ∀ t : ℝ, actualPuncturedHamiltonian.clock i t initialPoint = phaseLineCurve i initialPoint t := by
  have h := actualMaximalTimeEval_extends (s := 0) (x := initialPoint)
    (actualPuncturedHamiltonian.stationary_smooth i) isOpen_univ ordConnected_univ
    (mem_univ (0:ℝ)) (phaseLineCurve i initialPoint)
    (fun t _ => phaseLineCurve_original_ode i initialPoint (initial_line_avoids_deleted i t))
    (phaseLineCurve_zero i initialPoint)
  exact ⟨Subset.antisymm (subset_univ _) h.1,fun t => h.2 (mem_univ t)⟩

def horizontallyShiftedPoint : Patch := ⟨(unitConfig 0,0),by
  intro h
  have he := congrFun h (1:Index)
  change unitConfig 0 1 = 1 at he
  rw [unitConfig_other (by decide : (1:Index) ≠ 0)] at he
  exact zero_ne_one he⟩

theorem first_original_clock_reaches_shiftedPoint :
    actualPuncturedHamiltonian.clock 0 1 initialPoint = horizontallyShiftedPoint := by
  apply Subtype.ext
  rw [(initial_clocks_exact 0).2 1,phaseLineCurve_val 0 initialPoint 1 (initial_line_avoids_deleted 0 1)]
  change (0:Phase) + 1 • horizontal 0 = horizontal 0
  simp

#print axioms phaseLineCurve_original_ode
#print axioms both_original_fields_complete_at_initialPoint
#print axioms initial_clocks_exact
#print axioms first_original_clock_reaches_shiftedPoint
end CannasHarness.Smooth.Ch18SingleStartPunctured
