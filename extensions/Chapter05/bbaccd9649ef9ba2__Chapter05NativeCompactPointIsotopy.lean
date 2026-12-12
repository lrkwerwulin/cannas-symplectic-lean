import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Compactly supported point transport on the actual plane. A radial
cutoff of rotation about the midpoint sends either endpoint to the
other. The inverse has opposite angle at the same invariant radius. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeCompactPointIsotopy
open Set
open scoped Topology

private def spinAngle (c : ℂ) (r : ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  t * Real.pi * max 0 (min 1 (r + 1 - ‖z - c‖))

private theorem continuous_spinAngle (c : ℂ) (r : ℝ) :
    Continuous (fun v : ℝ × ℂ => spinAngle c r v.1 v.2) := by
  unfold spinAngle
  exact (continuous_fst.mul continuous_const).mul
    (continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_snd.sub continuous_const).norm))))

private def spin (c : ℂ) (r t : ℝ) (z : ℂ) : ℂ :=
  c + (Circle.exp (spinAngle c r t z) : ℂ) * (z - c)

private theorem continuous_spin (c : ℂ) (r : ℝ) :
    Continuous (fun v : ℝ × ℂ => spin c r v.1 v.2) := by
  unfold spin
  exact continuous_const.add
    ((continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_spinAngle c r))).mul
      (continuous_snd.sub continuous_const))

private theorem spin_radius (c : ℂ) (r t : ℝ) (z : ℂ) :
    ‖spin c r t z - c‖ = ‖z - c‖ := by
  simp only [spin, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]

private theorem spinAngle_spin (c : ℂ) (r t u : ℝ) (z : ℂ) :
    spinAngle c r u (spin c r t z) = spinAngle c r u z := by
  unfold spinAngle
  rw [spin_radius]

private theorem spinAngle_neg (c : ℂ) (r t : ℝ) (z : ℂ) :
    spinAngle c r (-t) z = -spinAngle c r t z := by simp [spinAngle]

private theorem spin_neg_spin (c : ℂ) (r t : ℝ) (z : ℂ) :
    spin c r (-t) (spin c r t z) = z := by
  change c + (Circle.exp (spinAngle c r (-t) (spin c r t z)) : ℂ) *
    (c + (Circle.exp (spinAngle c r t z) : ℂ) * (z - c) - c) = z
  rw [spinAngle_spin, spinAngle_neg, add_sub_cancel_left, ← mul_assoc, ← Circle.coe_mul,
    ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]

private theorem spin_outside (c : ℂ) (r t : ℝ) {z : ℂ} (hz : r + 1 < ‖z - c‖) :
    spin c r t z = z := by
  have hv : r + 1 - ‖z - c‖ < 0 := sub_neg.mpr hz
  have hv' : r + 1 - ‖z - c‖ ≤ 1 := hv.le.trans zero_le_one
  simp [spin, spinAngle, min_eq_right hv', max_eq_left hv.le, add_sub_cancel]

set_option maxHeartbeats 1500000 in
private def spinHomeomorph (c : ℂ) (r t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := spin c r t
  invFun := spin c r (-t)
  left_inv := spin_neg_spin c r t
  right_inv z := by simpa only [neg_neg] using spin_neg_spin c r (-t) z
  continuous_toFun := by
    have ht : Continuous (fun z : ℂ => ((t, z) : ℝ × ℂ)) :=
      continuous_const.prodMk continuous_id
    exact (continuous_spin c r).comp ht
  continuous_invFun := by
    have ht : Continuous (fun z : ℂ => ((-t, z) : ℝ × ℂ)) :=
      continuous_const.prodMk continuous_id
    exact (continuous_spin c r).comp ht

set_option maxHeartbeats 1100000 in
theorem complex_compact_point_isotopy (p q : ℂ) :
    ∃ (K : Set ℂ) (H : ℝ → ℂ ≃ₜ ℂ), IsCompact K ∧
      (Continuous (fun v : ℝ × ℂ => H v.1 v.2)) ∧
      (Continuous (fun v : ℝ × ℂ => (H v.1).symm v.2)) ∧
      (∀ z, H 0 z = z) ∧ H 1 p = q ∧ (∀ t z, z ∉ K → H t z = z) := by
  let c : ℂ := (p + q) / 2
  let r : ℝ := ‖p - c‖
  refine ⟨Metric.closedBall c (r + 1), spinHomeomorph c r, isCompact_closedBall _ _,
    continuous_spin c r, (continuous_spin c r).comp (continuous_fst.neg.prodMk continuous_snd),
    ?_, ?_, ?_⟩
  · intro z
    change spin c r 0 z = z
    simp [spin, spinAngle, add_sub_cancel]
  · change spin c r 1 p = q
    have hr : spinAngle c r 1 p = Real.pi := by simp [spinAngle, r]
    simp only [spin, hr, Circle.coe_exp, Complex.exp_pi_mul_I]
    dsimp only [c]
    ring
  · intro t z hz
    change spin c r t z = z
    apply spin_outside
    simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hz

/-- A jointly continuous family of global homeomorphisms, with jointly
continuous inverses, sends any point of the actual real plane to any
other without moving points off one fixed compact support. -/
theorem realPlane_compact_point_isotopy (p q : ℝ × ℝ) :
    ∃ (K : Set (ℝ × ℝ)) (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsCompact K ∧
      (Continuous (fun v : ℝ × (ℝ × ℝ) => H v.1 v.2)) ∧
      (Continuous (fun v : ℝ × (ℝ × ℝ) => (H v.1).symm v.2)) ∧
      (∀ z, H 0 z = z) ∧ H 1 p = q ∧ (∀ t z, z ∉ K → H t z = z) := by
  let E := Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨K, G, hK, hG, hGi, h0, h1, hfix⟩ := complex_compact_point_isotopy (E.symm p) (E.symm q)
  refine ⟨E '' K, fun t => (E.symm.trans (G t)).trans E, hK.image E.continuous,
    E.continuous.comp (hG.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))),
    E.continuous.comp (hGi.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))),
    ?_, ?_, ?_⟩
  · intro z
    change E (G 0 (E.symm z)) = z
    rw [h0, E.apply_symm_apply]
  · change E (G 1 (E.symm p)) = q
    rw [h1, E.apply_symm_apply]
  · intro t z hz
    change E (G t (E.symm z)) = z
    rw [hfix t _ (fun hp => hz ⟨E.symm z, hp, E.apply_symm_apply z⟩), E.apply_symm_apply]

#print axioms complex_compact_point_isotopy
#print axioms realPlane_compact_point_isotopy
end CannasHarness.Ch05NativeCompactPointIsotopy
