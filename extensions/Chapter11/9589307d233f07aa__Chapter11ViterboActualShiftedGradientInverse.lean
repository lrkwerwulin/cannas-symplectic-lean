import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual inverse of the shifted Hamiltonian gradient, from the Banach
fixed-point construction, with the sharp inverse Lipschitz bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology
open scoped NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualShiftedGradientInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboShiftedGrad (k : ℝ≥0) (p : E→E) (x : E) : E :=
  p x+(k:ℝ)•x

def actualViterboShiftFixedMap (k : ℝ≥0) (p : E→E) (u x : E) : E :=
  ((k:ℝ)⁻¹)•(u-p x)

theorem actual_viterbo_bounded_hessian_gradient_lipschitz (p : E→E) (L : ℝ≥0)
    (hp : Differentiable ℝ p) (hB : ∀v,‖fderiv ℝ p v‖≤(L:ℝ)) :
    LipschitzWith L p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set E))
    (fun z _=>hp z) (fun z _=>hB z) (convex_univ) (mem_univ y) (mem_univ x)

theorem actual_viterbo_shift_fixed_map_contracts {L k : ℝ≥0}
    (hBk : L<k) (p : E→E) (hL : LipschitzWith L p) (u : E) :
    ContractingWith (L/k) (actualViterboShiftFixedMap k p u) := by
  have hk : 0<k := (by positivity : 0≤L).trans_lt hBk
  refine ⟨(div_lt_iff₀ hk).2 (by simpa only [one_mul] using hBk),?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hp := hL.dist_le_mul y x
  rw [dist_comm y x] at hp
  simp only [dist_eq_norm] at hp ⊢
  unfold actualViterboShiftFixedMap
  have he : (u-p x)-(u-p y)=p y-p x := by abel
  have hkInv : (0:ℝ)≤(k:ℝ)⁻¹ := inv_nonneg.mpr k.2
  rw [←smul_sub,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hkInv]
  calc
    _≤(k:ℝ)⁻¹*((L:ℝ)*‖x-y‖) := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr k.2)
    _=_ := by rw [NNReal.coe_div,div_eq_mul_inv]; ring

variable [CompleteSpace E]

def actualViterboShiftInverse {L k : ℝ≥0} (hBk : L<k) (p : E→E)
    (hL : LipschitzWith L p) (u : E) : E :=
  ContractingWith.fixedPoint (actualViterboShiftFixedMap k p u)
    (actual_viterbo_shift_fixed_map_contracts hBk p hL u)

theorem actual_viterbo_shift_inverse_fixedPt {L k : ℝ≥0} (hBk : L<k) (p : E→E)
    (hL : LipschitzWith L p) (u : E) :
    IsFixedPt (actualViterboShiftFixedMap k p u) (actualViterboShiftInverse hBk p hL u) :=
  (actual_viterbo_shift_fixed_map_contracts hBk p hL u).fixedPoint_isFixedPt

theorem actual_viterbo_shift_actual_left_inverse {L k : ℝ≥0} (hBk : L<k) (p : E→E)
    (hL : LipschitzWith L p) :
    LeftInverse (actualViterboShiftInverse hBk p hL) (actualViterboShiftedGrad k p) := by
  intro x
  have hk : (0:ℝ)<k := NNReal.coe_pos.mpr ((by positivity : 0≤L).trans_lt hBk)
  have hfix : IsFixedPt (actualViterboShiftFixedMap k p (actualViterboShiftedGrad k p x)) x := by
    change ((k:ℝ)⁻¹)•(p x+(k:ℝ)•x-p x)=x
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
  exact ((actual_viterbo_shift_fixed_map_contracts hBk p hL
    (actualViterboShiftedGrad k p x)).fixedPoint_unique hfix).symm

theorem actual_viterbo_shift_actual_right_inverse {L k : ℝ≥0} (hBk : L<k) (p : E→E)
    (hL : LipschitzWith L p) :
    RightInverse (actualViterboShiftInverse hBk p hL) (actualViterboShiftedGrad k p) := by
  intro u
  let x := actualViterboShiftInverse hBk p hL u
  have hk : (0:ℝ)<k := NNReal.coe_pos.mpr ((by positivity : 0≤L).trans_lt hBk)
  have hfix := (actual_viterbo_shift_inverse_fixedPt hBk p hL u).eq
  change ((k:ℝ)⁻¹)•(u-p x)=x at hfix
  have hmul : u-p x=(k:ℝ)•x := by
    have h := congrArg (fun y : E=>(k:ℝ)•y) hfix
    simpa only [smul_smul,mul_inv_cancel₀ hk.ne',one_smul] using h
  change p x+(k:ℝ)•x=u
  rw [←hmul]
  abel

theorem actual_viterbo_shift_inverse_lipschitz {L k : ℝ≥0} (hBk : L<k) (p : E→E)
    (hL : LipschitzWith L p) :
    LipschitzWith ((k-L)⁻¹) (actualViterboShiftInverse hBk p hL) := by
  have hk : (0:ℝ)<k := NNReal.coe_pos.mpr ((by positivity : 0≤L).trans_lt hBk)
  have hLk : (L:ℝ)<k := NNReal.coe_lt_coe.mpr hBk
  have hpos : (0:ℝ)<(k:ℝ)-(L:ℝ) := sub_pos.mpr hLk
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hc (w : E) : dist (actualViterboShiftFixedMap k p u w)
      (actualViterboShiftFixedMap k p v w)≤(k:ℝ)⁻¹*dist u v := by
    rw [dist_eq_norm,dist_eq_norm,actualViterboShiftFixedMap,actualViterboShiftFixedMap,←smul_sub]
    have he : (u-p w)-(v-p w)=u-v := by abel
    have hkInv : (0:ℝ)≤(k:ℝ)⁻¹ := inv_nonneg.mpr hk.le
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hkInv]
  have hd := (actual_viterbo_shift_fixed_map_contracts hBk p hL u).fixedPoint_lipschitz_in_map
    (actual_viterbo_shift_fixed_map_contracts hBk p hL v) hc
  change dist (actualViterboShiftInverse hBk p hL u) (actualViterboShiftInverse hBk p hL v)≤_ at hd
  refine hd.trans_eq ?_
  rw [NNReal.coe_inv,NNReal.coe_sub hBk.le,NNReal.coe_div]
  have hden : 1-(L:ℝ)/(k:ℝ)=((k:ℝ)-(L:ℝ))/(k:ℝ) := by field_simp
  rw [hden]
  field_simp

#print axioms actual_viterbo_bounded_hessian_gradient_lipschitz
#print axioms actual_viterbo_shift_actual_left_inverse
#print axioms actual_viterbo_shift_actual_right_inverse
#print axioms actual_viterbo_shift_inverse_lipschitz
end CannasHarness.Smooth.Ch11ViterboActualShiftedGradientInverse

