import CannasHarness.Chapter11ViterboActualContinuousHamiltonianCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The exact interval ODE with matching endpoint extends to a globally
smooth real periodic orbit. The derivative through the seam follows from
a genuine cyclic integral primitive, not from differentiating a sawtooth
representative there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicLift
open Ch11ViterboActualContinuousHamiltonianCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem actual_viterbo_hasDerivAt_smooth_ode (Z : E→E) (hZ : ContDiff ℝ ∞ Z)
    (x : ℝ→E) (hD : ∀ t,HasDerivAt x (Z (x t)) t) : ContDiff ℝ ∞ x := by
  have hd : Differentiable ℝ x := fun t=>(hD t).differentiableAt
  have hde : deriv x=Z∘x := funext fun t=>(hD t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n hi =>
    have hh : ContDiff ℝ (n+1 : ℕ∞ω) x := by
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨hd,by simp,?_⟩
      rw [hde]
      exact (contDiff_infty.mp hZ n).comp hi
    exact_mod_cast hh

theorem actual_viterbo_smooth_real_periodic_extension (Z : E→E) (hZ : ContDiff ℝ ∞ Z)
    (T : ℝ) (hT : 0<T) (x : ℝ→E) (hx : ActualViterboHamiltonianCurve Z T x) :
    ∃ Γ : ℝ→E,EqOn Γ x (Icc 0 T) ∧ Periodic Γ T ∧ ContDiff ℝ ∞ Γ ∧
      ∀ t,HasDerivAt Γ (Z (Γ t)) t := by
  letI : Fact (0<T) := ⟨hT⟩
  obtain ⟨hxC,hEnd,hxD⟩ := hx
  let z : ℝ→E := fun t=>AddCircle.liftIco T 0 x (t:AddCircle T)
  have hzC : Continuous z :=
    (AddCircle.liftIco_zero_continuous hEnd.symm hxC).comp (AddCircle.continuous_mk' T)
  have hzP : Periodic z T := by
    intro t
    change AddCircle.liftIco T 0 x ((t+T:ℝ):AddCircle T)=AddCircle.liftIco T 0 x (t:AddCircle T)
    rw [AddCircle.coe_add_period]
  have hzEq : EqOn z x (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · subst t
      change AddCircle.liftIco T 0 x (T:AddCircle T)=x T
      rw [AddCircle.coe_period,←AddCircle.coe_zero,AddCircle.liftIco_zero_coe_apply ⟨le_rfl,hT⟩,hEnd]
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1,h⟩
  let F : ℝ→E := Z∘z
  have hFC : Continuous F := hZ.continuous.comp hzC
  have hFP : Periodic F T := hzP.comp Z
  let Γ : ℝ→E := fun t=>x 0+∫ u in (0:ℝ)..t,F u
  have hEq : EqOn Γ x (Icc 0 T) := by
    intro t ht
    have hh := (actual_viterbo_integral_iff_interior_ode Z hZ.continuous T hT.le x hxC).mp hxD
      0 t le_rfl ht.1 ht.2
    have hi : (∫ u in (0:ℝ)..t,F u)=∫ u in (0:ℝ)..t,Z (x u) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro u hu
      change Z (z u)=Z (x u)
      rw [hzEq ⟨hu.1,hu.2.trans ht.2⟩]
    change x 0+(∫ u in (0:ℝ)..t,F u)=x t
    rw [hi,←hh]
    abel
  have hFT : (∫ u in (0:ℝ)..T,F u)=0 := by
    have he := hEq (right_mem_Icc.mpr hT.le : T∈Icc (0:ℝ) T)
    change x 0+(∫ u in (0:ℝ)..T,F u)=x T at he
    rw [hEnd] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hP : Periodic Γ T := by
    intro t
    change x 0+(∫ u in (0:ℝ)..(t+T),F u)=x 0+(∫ u in (0:ℝ)..t,F u)
    rw [hFP.intervalIntegral_add_eq_add 0 t (fun _ _=>hFC.intervalIntegrable _ _),
      zero_add,hFT,add_zero]
  have hΓz : Γ=z := by
    funext t
    let r := toIcoMod hT 0 t
    let m := toIcoDiv hT 0 t
    have hr : r∈Ico (0:ℝ) T := toIcoMod_mem_Ico' hT t
    have ht : r+m•T=t := toIcoMod_add_toIcoDiv_zsmul hT 0 t
    have hrc : r∈Icc (0:ℝ) T := ⟨hr.1,hr.2.le⟩
    rw [←ht,(hP.zsmul m) r,(hzP.zsmul m) r,hEq hrc,hzEq hrc]
  have hΓD (t : ℝ) : HasDerivAt Γ (Z (Γ t)) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hFC.intervalIntegrable 0 t)
      hFC.stronglyMeasurable.stronglyMeasurableAtFilter hFC.continuousAt
    have hF : F t=Z (Γ t) := by rw [hΓz]; rfl
    exact hF ▸ hd.const_add (x 0)
  exact ⟨Γ,hEq,hP,actual_viterbo_hasDerivAt_smooth_ode Z hZ Γ hΓD,hΓD⟩

#print axioms actual_viterbo_smooth_real_periodic_extension
end CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicLift
