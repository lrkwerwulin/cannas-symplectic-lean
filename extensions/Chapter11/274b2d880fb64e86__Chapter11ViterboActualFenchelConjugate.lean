import CannasHarness.Chapter11ViterboActualStrongShiftTaylor

/-! The genuine Fenchel conjugate of the actual shifted Hamiltonian,
constructed from the unique maximizer, with its true derivative and sharp
dual strong convex lower bound. No Fenchel gradient or strong-convexity witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory Asymptotics
open scoped ContDiff NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualStrongShiftTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboFenchelValues (k : ℝ≥0) (H : E→ℝ) (u : E) : Set ℝ :=
  range (fun x=>⟪u,x⟫-actualViterboShiftedHamiltonian k H x)

def actualViterboFenchelDual (k : ℝ≥0) (H : E→ℝ) (u : E) : ℝ :=
  sSup (actualViterboFenchelValues k H u)

variable [CompleteSpace E]

theorem actual_viterbo_fenchel_values_isGreatest {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u : E) :
    let x := actualViterboShiftInverse hBk p hL u
    IsGreatest (actualViterboFenchelValues k H u) (⟪u,x⟫-actualViterboShiftedHamiltonian k H x) := by
  let x := actualViterboShiftInverse hBk p hL u
  have hQ : actualViterboShiftedGrad k p x=u := actual_viterbo_shift_actual_right_inverse hBk p hL u
  refine ⟨⟨x,rfl⟩,?_⟩
  rintro a ⟨y,rfl⟩
  have he : x+(y-x)=y := by abel
  have hlo := (actual_viterbo_shifted_support_bounds k H p hH hL x (y-x)).1
  rw [he,hQ,inner_sub_right] at hlo
  have hpos : 0≤((k:ℝ)-(L:ℝ))/2*‖y-x‖^2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hBk.le)) (by norm_num)) (sq_nonneg _)
  change ⟪u,y⟫-actualViterboShiftedHamiltonian k H y≤⟪u,x⟫-actualViterboShiftedHamiltonian k H x
  linarith only [hlo,hpos]

theorem actual_viterbo_fenchel_value_formula {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u : E) :
    let x := actualViterboShiftInverse hBk p hL u
    actualViterboFenchelDual k H u=⟪u,x⟫-actualViterboShiftedHamiltonian k H x :=
  (actual_viterbo_fenchel_values_isGreatest hBk H p hH hL u).csSup_eq

theorem actual_viterbo_fenchel_dominates_every_candidate {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u z : E) :
    ⟪u,z⟫-actualViterboShiftedHamiltonian k H z≤actualViterboFenchelDual k H u := by
  rw [actual_viterbo_fenchel_value_formula hBk H p hH hL]
  exact (actual_viterbo_fenchel_values_isGreatest hBk H p hH hL u).2 ⟨z,rfl⟩

theorem actual_viterbo_fenchel_dual_remainder {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u v : E) :
    let x := actualViterboShiftInverse hBk p hL u
    let G := actualViterboFenchelDual k H
    0≤G (u+v)-G u-⟪x,v⟫ ∧
      G (u+v)-G u-⟪x,v⟫≤(((k-L)⁻¹ : ℝ≥0):ℝ)*‖v‖^2 := by
  let P := actualViterboShiftInverse hBk p hL
  let F := actualViterboShiftedHamiltonian k H
  let G := actualViterboFenchelDual k H
  have hu : G u=⟪u,P u⟫-F (P u) := actual_viterbo_fenchel_value_formula hBk H p hH hL u
  have huv : G (u+v)=⟪u+v,P (u+v)⟫-F (P (u+v)) :=
    actual_viterbo_fenchel_value_formula hBk H p hH hL (u+v)
  have hLo : ⟪u+v,P u⟫-F (P u)≤G (u+v) :=
    actual_viterbo_fenchel_dominates_every_candidate hBk H p hH hL (u+v) (P u)
  have hHi : ⟪u,P (u+v)⟫-F (P (u+v))≤G u :=
    actual_viterbo_fenchel_dominates_every_candidate hBk H p hH hL u (P (u+v))
  have hdist : ‖P (u+v)-P u‖≤(((k-L)⁻¹ : ℝ≥0):ℝ)*‖v‖ := by
    have h := (actual_viterbo_shift_inverse_lipschitz hBk p hL).dist_le_mul (u+v) u
    simpa only [dist_eq_norm,add_sub_cancel_left] using h
  change 0≤G (u+v)-G u-⟪P u,v⟫ ∧ G (u+v)-G u-⟪P u,v⟫≤_
  constructor
  · rw [inner_add_left,real_inner_comm (P u) v] at hLo
    linarith only [hu,hLo]
  · rw [inner_add_left,real_inner_comm (P (u+v)) v] at huv
    calc
      _≤⟪P (u+v)-P u,v⟫ := by
        rw [inner_sub_left]
        linarith only [huv,hHi]
      _≤‖P (u+v)-P u‖*‖v‖ := by
        refine (le_abs_self _).trans ?_
        rw [←Real.norm_eq_abs]
        exact norm_inner_le_norm _ _
      _≤_ := by
        rw [pow_two,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hdist (norm_nonneg v)

theorem actual_viterbo_fenchel_dual_hasFDerivAt {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u : E) :
    HasFDerivAt (actualViterboFenchelDual k H) (innerSL ℝ (actualViterboShiftInverse hBk p hL u)) u := by
  let C : ℝ := (((k-L)⁻¹ : ℝ≥0):ℝ)
  have hC : 0≤C := NNReal.coe_nonneg _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have hP : 0<C+1 := by linarith
  have hrad : 0<ε/(C+1) := div_pos hε hP
  filter_upwards [Metric.ball_mem_nhds (0:E) hrad] with v hv
  have hv' : ‖v‖<ε/(C+1) := by simpa only [Metric.mem_ball,dist_zero_right] using hv
  have h₁ : C*‖v‖≤ε := by
    calc
      _≤(C+1)*‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _≤ε := by linarith only [(lt_div_iff₀ hP).mp hv']
  have hr := actual_viterbo_fenchel_dual_remainder hBk H p hH hL u v
  simp only [innerSL_apply_apply,Real.norm_eq_abs,abs_of_nonneg hr.1]
  refine hr.2.trans ?_
  rw [pow_two,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg v)

theorem actual_viterbo_fenchel_dual_strong_support {L k : ℝ≥0} (hBk : L<k) (H : E→ℝ)
    (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u v : E) :
    let x := actualViterboShiftInverse hBk p hL u
    actualViterboFenchelDual k H u+⟪x,v⟫+(1/(2*((k:ℝ)+(L:ℝ))))*‖v‖^2≤
      actualViterboFenchelDual k H (u+v) := by
  let x := actualViterboShiftInverse hBk p hL u
  let F := actualViterboShiftedHamiltonian k H
  let G := actualViterboFenchelDual k H
  let A : ℝ := (k:ℝ)+(L:ℝ)
  let z := A⁻¹•v
  have hk : 0<(k:ℝ) := NNReal.coe_pos.mpr ((by positivity : 0≤L).trans_lt hBk)
  have ha : 0<A := add_pos_of_pos_of_nonneg hk L.2
  have hQ : actualViterboShiftedGrad k p x=u := actual_viterbo_shift_actual_right_inverse hBk p hL u
  have hs := (actual_viterbo_shifted_support_bounds k H p hH hL x z).2
  rw [hQ] at hs
  have h_F : F (x+z)≤F x+⟪u,z⟫+(A/2)*‖z‖^2 := by
    change F (x+z)-F x-⟪u,z⟫≤(A/2)*‖z‖^2 at hs
    linarith only [hs]
  have hG : G u=⟪u,x⟫-F x := actual_viterbo_fenchel_value_formula hBk H p hH hL u
  have hFen := actual_viterbo_fenchel_dominates_every_candidate hBk H p hH hL (u+v) (x+z)
  have hc : ⟪v,z⟫-(A/2)*‖z‖^2=(1/(2*A))*‖v‖^2 := by
    have hA_inv : 0≤A⁻¹ := inv_nonneg.mpr ha.le
    unfold z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg hA_inv]
    field_simp
    ring
  change G u+⟪x,v⟫+(1/(2*A))*‖v‖^2≤G (u+v)
  rw [←hc,hG]
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm x v] at hFen
  exact show ⟪u,x⟫-F x+⟪x,v⟫+(⟪v,z⟫-(A/2)*‖z‖^2)≤G (u+v)
    from by linarith only [h_F,hFen]

#print axioms actual_viterbo_fenchel_values_isGreatest
#print axioms actual_viterbo_fenchel_dual_hasFDerivAt
#print axioms actual_viterbo_fenchel_dual_strong_support
end CannasHarness.Smooth.Ch11ViterboActualFenchelConjugate

