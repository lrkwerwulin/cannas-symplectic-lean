import CannasHarness.Chapter18SingleStartPuncturedLevelTopology
import CannasHarness.Chapter18SingleStartPuncturedAffineTrajectories

/-! Actual maximal domain at the point reached by the first complete
axis. The second original trajectory reaches the missing point at
finite time in the ambient plane and cannot continue in this manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10900000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18SingleStartPunctured

open Ch18JointRegular Ch06ActualTimeFlow
local notation "Patch" => puncturedPhase
local notation "IP" => 𝓘(ℝ,Phase)
local notation "IR" => 𝓘(ℝ,ℝ)

def shiftedLevelPoint : ActualZeroLevel := ⟨horizontallyShiftedPoint,rfl⟩

theorem shifted_second_ambient_coordinates (t : ℝ) :
    (ambientPhaseLine 1 horizontallyShiftedPoint t).1 0 = 1 ∧
    (ambientPhaseLine 1 horizontallyShiftedPoint t).1 1 = t ∧
    (ambientPhaseLine 1 horizontallyShiftedPoint t).2 = 0 := by
  refine ⟨?_,?_,?_⟩
  · change unitConfig 0 0 + t*unitConfig 1 0 = 1
    rw [unitConfig_same,unitConfig_other (by decide : (0:Index) ≠ 1),mul_zero,add_zero]
  · change unitConfig 0 1 + t*unitConfig 1 1 = t
    rw [unitConfig_same,unitConfig_other (by decide : (1:Index) ≠ 0),mul_one,zero_add]
  · change (0:Config) + t • 0 = 0
    simp

theorem shifted_second_missing_at_one :
    ambientPhaseLine 1 horizontallyShiftedPoint 1 = (deletedConfig,0) := by
  have h := shifted_second_ambient_coordinates 1
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
  · exact h.2.2

theorem shifted_second_allowed_before_one {t : ℝ} (ht : t<1) :
    ambientPhaseLine 1 horizontallyShiftedPoint t ∈ puncturedPhase := by
  intro h
  have ht' := congrFun h (1:Index)
  rw [(shifted_second_ambient_coordinates t).2.1] at ht'
  exact (ne_of_lt ht) ht'

theorem shifted_second_clock_on_Iio :
    Iio (1:ℝ) ⊆ actualPuncturedHamiltonian.domain (1:Index) horizontallyShiftedPoint ∧
      EqOn (fun t : ℝ => actualPuncturedHamiltonian.clock (1:Index) t horizontallyShiftedPoint)
        (phaseLineCurve (1:Index) horizontallyShiftedPoint) (Iio (1:ℝ)) :=
  actualMaximalTimeEval_extends (s := 0) (x := horizontallyShiftedPoint)
    (actualPuncturedHamiltonian.stationary_smooth 1) isOpen_Iio ordConnected_Iio (by norm_num)
    (phaseLineCurve 1 horizontallyShiftedPoint)
    (fun t ht => phaseLineCurve_original_ode 1 horizontallyShiftedPoint (shifted_second_allowed_before_one ht))
    (phaseLineCurve_zero 1 horizontallyShiftedPoint)

/-- This is nonexistence of a true extension to time 1, not a timeout
or an inference obtained merely by inspecting an explicit curve. -/
theorem shifted_second_native_finite_time_block :
    (1:ℝ) ∉ actualPuncturedHamiltonian.domain (1:Index) horizontallyShiftedPoint := by
  intro hm
  let T := ambientPhaseLine (1:Index) horizontallyShiftedPoint
  let g : ℝ → Patch := fun t => actualPuncturedHamiltonian.clock (1:Index) t horizontallyShiftedPoint
  let F : ℝ → Phase := Subtype.val ∘ g
  have hO := actualPuncturedHamiltonian.clock_ode (1:Index) horizontallyShiftedPoint hm
  have hFc : ContinuousAt F (1:ℝ) := continuous_subtype_val.continuousAt.comp hO.continuousAt
  have hTc : ContinuousAt T (1:ℝ) :=
    (ambientPhaseLine_smooth (1:Index) horizontallyShiftedPoint).continuous.continuousAt
  have he : F =ᶠ[𝓝[<] (1:ℝ)] T := by
    filter_upwards [eventually_mem_nhdsWithin (s := Iio (1:ℝ)) (a := (1:ℝ))] with r hr
    change (actualPuncturedHamiltonian.clock (1:Index) r horizontallyShiftedPoint).val = _
    have h := congrArg (fun y : Patch => y.val) (shifted_second_clock_on_Iio.2 hr)
    exact h.trans (phaseLineCurve_val 1 horizontallyShiftedPoint r (shifted_second_allowed_before_one hr))
  have hF₁ : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (F 1)) := hFc.continuousWithinAt
  have hF₂ : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (T 1)) := hTc.continuousWithinAt.congr' he.symm
  have ht : F 1 = T 1 := tendsto_nhds_unique hF₁ hF₂
  have hN : (F 1).1 ≠ deletedConfig := (g 1).property
  exact hN ((congrArg Prod.fst ht).trans (congrArg Prod.fst shifted_second_missing_at_one))

/-- The maximal signed-time domain is exactly the stated open
half-line; no isolated branch after the missing point can be part
of the same native maximal trajectory. -/
theorem shifted_second_exact_native_maximal_domain :
    actualPuncturedHamiltonian.domain (1:Index) horizontallyShiftedPoint = Iio (1:ℝ) := by
  apply Subset.antisymm ?_ shifted_second_clock_on_Iio.1
  intro t ht
  by_contra hw
  have hw' : (1:ℝ) ≤ t := le_of_not_gt hw
  have h0 : (0:ℝ) ∈ actualPuncturedHamiltonian.domain (1:Index) horizontallyShiftedPoint :=
    shifted_second_clock_on_Iio.1 (by norm_num)
  have hI := actualMaximalTimeDomain_ordConnected (actualPuncturedHamiltonian.stationary (1:Index)) (0:ℝ) horizontallyShiftedPoint
  exact shifted_second_native_finite_time_block (hI.out h0 ht ⟨by norm_num,hw'⟩)

theorem second_clock_blocks_after_first_complete_clock :
    actualPuncturedHamiltonian.domain (1:Index) (actualPuncturedHamiltonian.clock (0:Index) 1 initialPoint) = Iio (1:ℝ) := by
  rw [first_original_clock_reaches_shiftedPoint,shifted_second_exact_native_maximal_domain]

theorem shifted_second_no_complete_integral_curve :
    ¬ ∃ γ : ℝ → Patch, γ 0 = horizontallyShiftedPoint ∧
      IsMIntegralCurve (I := IP) γ (actualPuncturedHamiltonian.field 1).atPoint := by
  rintro ⟨γ,h0,hγ⟩
  have hExt := actualMaximalTimeEval_extends (s := 0) (x := horizontallyShiftedPoint)
    (actualPuncturedHamiltonian.stationary_smooth 1) isOpen_univ ordConnected_univ (mem_univ (0:ℝ))
    γ (fun t _ => hγ t) h0
  exact shifted_second_native_finite_time_block (hExt.1 (mem_univ (1:ℝ)))

/-- The same individual completeness at the original point does
not produce a global real action implementing the ORIGINAL generators.
The book's underlying space may support other real actions, which this
example neither uses nor excludes. -/
theorem no_global_real_action_with_original_Hamiltonian_generators :
    ¬ ∃ a : AddAction Config ActualZeroLevel,
      ∀ (i : Index) (p : ActualZeroLevel),
        IsMIntegralCurve (I := IP) (fun t : ℝ => (a.vadd (t • unitConfig i) p).val)
          (actualPuncturedHamiltonian.field i).atPoint := by
  rintro ⟨a,h⟩
  refine shifted_second_no_complete_integral_curve
    ⟨(fun t : ℝ => (a.vadd (t • unitConfig 1) shiftedLevelPoint).val),?_,h 1 shiftedLevelPoint⟩
  change (a.vadd ((0:ℝ) • unitConfig 1) shiftedLevelPoint).val = horizontallyShiftedPoint
  rw [zero_smul]
  exact congrArg (fun y : ActualZeroLevel => y.val) (a.zero_vadd shiftedLevelPoint)

#print axioms shifted_second_missing_at_one
#print axioms shifted_second_native_finite_time_block
#print axioms shifted_second_exact_native_maximal_domain
#print axioms second_clock_blocks_after_first_complete_clock
#print axioms no_global_real_action_with_original_Hamiltonian_generators
end CannasHarness.Smooth.Ch18SingleStartPunctured
