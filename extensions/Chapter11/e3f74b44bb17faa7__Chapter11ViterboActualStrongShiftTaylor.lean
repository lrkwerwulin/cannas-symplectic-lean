import CannasHarness.Chapter11ViterboActualShiftedGradientInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The true shifted Hamiltonian H + (k/2)||x||², exact gradient and
quadratic Taylor bounds from a globally Lipschitz original gradient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualStrongShiftTaylor
open Ch11ViterboActualShiftedGradientInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_exact_half_taylor_bound (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (x v : E) :
    ‖H (x+v)-H x-⟪p x,v⟫‖≤((L:ℝ)/2)*‖v‖^2 := by
  let F : ℝ→ℝ := fun t=>H (x+t•v)-t*⟪p x,v⟫
  let D : ℝ→ℝ := fun t=>⟪p (x+t•v)-p x,v⟫
  have hPath (t : ℝ) : HasDerivAt (fun r:ℝ=>x+r•v) v t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hF (t : ℝ) : HasDerivAt F (D t) t := by
    have hl : HasDerivAt (fun r:ℝ=>r*⟪p x,v⟫) ⟪p x,v⟫ t := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id t).mul_const ⟪p x,v⟫
    have hp := ((hH (x+t•v)).comp_hasDerivAt t (hPath t)).sub hl
    rw [innerSL_apply_apply] at hp
    change HasDerivAt F (⟪p (x+t•v),v⟫-⟪p x,v⟫) t at hp
    change HasDerivAt F ⟪p (x+t•v)-p x,v⟫ t
    rw [inner_sub_left]
    exact hp
  have hD : Continuous D := by
    have hpath : Continuous (fun t : ℝ=>x+t•v) := continuous_const.add (continuous_id.smul continuous_const)
    have h := hL.continuous.comp hpath
    exact (h.sub continuous_const).inner continuous_const
  have hi (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖D t‖≤((L:ℝ)*‖v‖^2)*t := by
    have hdiff : ‖p (x+t•v)-p x‖≤(L:ℝ)*‖(x+t•v)-x‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul (x+t•v) x
    have hv : ‖(x+t•v)-x‖=t*‖v‖ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    calc
      ‖D t‖≤‖p (x+t•v)-p x‖*‖v‖ := norm_inner_le_norm _ _
      _≤((L:ℝ)*(t*‖v‖))*‖v‖ :=
        mul_le_mul_of_nonneg_right (hdiff.trans_eq (by rw [hv])) (norm_nonneg _)
      _=_ := by ring
  have hFTC : (∫ t in (0:ℝ)..1,D t)=F 1-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hF t) (hD.intervalIntegrable 0 1)
  have he : F 1-F 0=H (x+v)-H x-⟪p x,v⟫ := by simp [F]; ring
  rw [←he,←hFTC]
  calc
    ‖∫ t in (0:ℝ)..1,D t‖≤∫ t in (0:ℝ)..1,‖D t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _≤∫ t in (0:ℝ)..1,((L:ℝ)*‖v‖^2)*t := intervalIntegral.integral_mono_on zero_le_one
      (hD.norm.intervalIntegrable 0 1) ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      hi
    _=((L:ℝ)*‖v‖^2)*(∫ t in (0:ℝ)..1,t) := intervalIntegral.integral_const_mul _ _
    _=_ := by rw [integral_id]; ring

def actualViterboShiftedHamiltonian (k : ℝ≥0) (H : E→ℝ) (x : E) : ℝ :=
  H x+((k:ℝ)/2)*‖x‖^2

theorem actual_viterbo_shifted_hamiltonian_hasFDerivAt (k : ℝ≥0) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (x : E) :
    HasFDerivAt (actualViterboShiftedHamiltonian k H)
      (innerSL ℝ (actualViterboShiftedGrad k p x)) x := by
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((k:ℝ)/2))
  have h := (hH x).add hq
  have he :
      innerSL ℝ (p x)+((k:ℝ)/2)•(2•innerSL ℝ x)=
        innerSL ℝ (actualViterboShiftedGrad k p x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [actualViterboShiftedGrad,smul_eq_mul,two_smul]
    ring
  exact he ▸ h

theorem actual_viterbo_shifted_support_bounds (k : ℝ≥0) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (x v : E) :
    ((k:ℝ)-(L:ℝ))/2*‖v‖^2 ≤
      actualViterboShiftedHamiltonian k H (x+v)-actualViterboShiftedHamiltonian k H x-
        ⟪actualViterboShiftedGrad k p x,v⟫ ∧
      actualViterboShiftedHamiltonian k H (x+v)-actualViterboShiftedHamiltonian k H x-
        ⟪actualViterboShiftedGrad k p x,v⟫ ≤ ((k:ℝ)+(L:ℝ))/2*‖v‖^2 := by
  have hh := actual_viterbo_exact_half_taylor_bound H p hH hL x v
  rw [Real.norm_eq_abs] at hh
  obtain ⟨hlo,hhi⟩ := abs_le.mp hh
  have hp : ‖x+v‖^2=‖x‖^2+2*⟪x,v⟫+‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_comm v x,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  have he :
      actualViterboShiftedHamiltonian k H (x+v)-actualViterboShiftedHamiltonian k H x-
        ⟪actualViterboShiftedGrad k p x,v⟫ =
        H (x+v)-H x-⟪p x,v⟫+((k:ℝ)/2)*‖v‖^2 := by
    unfold actualViterboShiftedHamiltonian actualViterboShiftedGrad
    rw [hp,inner_add_left,real_inner_smul_left]
    ring
  rw [he]
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

#print axioms actual_viterbo_exact_half_taylor_bound
#print axioms actual_viterbo_shifted_hamiltonian_hasFDerivAt
#print axioms actual_viterbo_shifted_support_bounds
end CannasHarness.Smooth.Ch11ViterboActualStrongShiftTaylor

