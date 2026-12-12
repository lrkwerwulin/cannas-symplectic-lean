import CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extreme moment values cannot carry a nonzero local linear direction.
This derives a full native orbit kernel later; no fixed point is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ExtremeLocalConeKernel
open CannasHarness.Chapter28CompactPatchSegmentLift
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A genuine linear subspace contained in the local germ at an extreme
point must be zero. The common small positive time is constructed. -/
theorem actual_extreme_local_subspace_eq_bot (P : Set V) (x : V)
    (hx : x∈P.extremePoints ℝ) (L : Submodule ℝ V) (r : ℝ) (hr : 0<r)
    (hLocal : ∀v∈L,‖v‖<r→x+v∈P) : L=⊥ := by
  apply L.eq_bot_iff.mpr
  intro v hv
  let gp := Path.segment x (x+v)
  let gm := Path.segment x (x-v)
  obtain ⟨t,ht0,ht1,hbp,hbm⟩ := exists_common_positive_path_time gp gm
    (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have ht : t∈Icc (0 : ℝ) 1 := ⟨ht0.le,ht1.le⟩
  have hp : gp.extend t=x+t•v := by
    change (Path.segment x (x+v)).extend t=_
    rw [Path.extend_apply _ ht,Path.segment_apply,AffineMap.lineMap_apply_module']
    simp only [add_sub_cancel_left,add_comm]
  have hm : gm.extend t=x+ -(t•v) := by
    change (Path.segment x (x-v)).extend t=_
    rw [Path.extend_apply _ ht,Path.segment_apply,AffineMap.lineMap_apply_module']
    simp only [sub_sub_cancel_left,smul_neg,add_comm]
  have hnp : ‖t•v‖<r := by
    rw [hp,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left] at hbp
    exact hbp
  have hnm : ‖-(t•v)‖<r := by
    rw [hm,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left] at hbm
    exact hbm
  have hpp := hLocal (t•v) (L.smul_mem t hv) hnp
  have hpm := hLocal (-(t•v)) (L.neg_mem (L.smul_mem t hv)) hnm
  have he : x+t•v=x := hx.2 hpp hpm (by
    simpa only [sub_eq_add_neg] using mem_openSegment_add_sub (𝕜 := ℝ) x (t•v))
  have hz : t•v=0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt ht0)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- No hidden dimension assumption: the full algebraic annihilator is
turned into continuous covectors by finite-dimensionality and killed by
an actual local cone germ. -/
theorem actual_extreme_local_annihilator_kernel_top
    (P : Set (D→L[ℝ]ℝ)) (x : D→L[ℝ]ℝ) (hx : x∈P.extremePoints ℝ)
    (K : Submodule ℝ D) (r : ℝ) (hr : 0<r)
    (hLocal : ∀l : D→L[ℝ]ℝ,(∀b∈K,l b=0)→‖l‖<r→x+l∈P) : K=⊤ := by
  have hz : K.dualAnnihilator=⊥ := by
    apply K.dualAnnihilator.eq_bot_iff.mpr
    intro l hl
    let lc : D→L[ℝ]ℝ := l.toContinuousLinearMap
    let L : Submodule ℝ (D→L[ℝ]ℝ) :=
      {carrier := {a | ∀b∈K,a b=0}
       zero_mem' := by intro b hb; rfl
       add_mem' := by intro a b ha hb c hc; change a c+b c=0; rw [ha c hc,hb c hc,add_zero]
       smul_mem' := by intro a b hb c hc; change a*b c=0; rw [hb c hc,mul_zero]}
    have hL : L=⊥ := actual_extreme_local_subspace_eq_bot P x hx L r hr (by
      intro a ha hna
      exact hLocal a ha hna)
    have hlc : lc∈L := (K.mem_dualAnnihilator l).mp hl
    have hlcz : lc=0 := by simpa only [hL,Submodule.mem_bot] using hlc
    ext b
    exact congrArg (fun a : D→L[ℝ]ℝ ↦ a b) hlcz
  exact Submodule.dualAnnihilator_eq_bot_iff.mp hz

end CannasHarness.Chapter28ExtremeLocalConeKernel
