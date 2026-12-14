import CannasHarness.Chapter24WeightedActualProjectivization

/-! Cannas §24.5 arbitrary weighted projective reduction: remove the
common divisor from the actual weights. The actual radian-circle
actions factor through a surjective power map and have identical
ambient orbits; the original signed levels differ only by the
explicit common coefficient. Global effective action and local
effective stabilizer orders are distinguished. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section
open Set
open scoped Topology BigOperators

namespace CannasHarness.Chapter24EffectiveWeightedProjectivization
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization

variable {n : ℕ}

def commonWeightGcd (w : Fin n → ℕ) : ℕ := Finset.univ.gcd w
def effectiveWeights (w : Fin n → ℕ) : Fin n → ℕ := fun i ↦ w i / commonWeightGcd w

theorem commonWeightGcd_pos (w : Fin n → ℕ) (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    0 < commonWeightGcd w := by
  apply Nat.pos_of_ne_zero
  exact Finset.gcd_ne_zero_iff.2 ⟨⟨0,hn⟩,Finset.mem_univ _,(hw _).ne'⟩

theorem weight_factor_exact (w : Fin n → ℕ) (i : Fin n) :
    w i = commonWeightGcd w * effectiveWeights w i :=
  (Nat.mul_div_cancel' (Finset.gcd_dvd (f := w) (Finset.mem_univ i))).symm

theorem effectiveWeights_pos (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    0 < effectiveWeights w i := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := weight_factor_exact w i
  rw [h,mul_zero] at he
  exact (hw i).ne' he

theorem support_gcd_factor_exact (w : Fin n → ℕ) (s : Finset (Fin n)) :
    s.gcd w = commonWeightGcd w * s.gcd (effectiveWeights w) := by
  calc
    s.gcd w = s.gcd (fun i ↦ commonWeightGcd w * effectiveWeights w i) :=
      Finset.gcd_congr rfl fun i _ ↦ weight_factor_exact w i
    _ = commonWeightGcd w * s.gcd (effectiveWeights w) := by
      rw [Finset.gcd_mul_left]
      simp

theorem effectiveWeights_gcd_one (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) :
    commonWeightGcd (effectiveWeights w) = 1 := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [mul_one]
  exact (support_gcd_factor_exact w Finset.univ).symm

theorem active_effective_order_ratio (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (z : Fin n → ℂ) :
    activeWeightGcd (effectiveWeights w) z = activeWeightGcd w z / commonWeightGcd w := by
  unfold activeWeightGcd
  rw [support_gcd_factor_exact w (activeCoordinates z),Nat.mul_div_cancel_left _ hd]

/-- Actual multiplication by the common divisor on the literal
radian circle, in multiplicative notation. -/
def radianPower (d : ℕ) (g : RadianGroup) : RadianGroup :=
  Multiplicative.ofAdd (d • Multiplicative.toAdd g)

theorem radianPower_preserves_product (d : ℕ) (g h : RadianGroup) :
    radianPower d (g*h) = radianPower d g * radianPower d h := by
  change Multiplicative.ofAdd (d • (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
    Multiplicative.ofAdd (d • Multiplicative.toAdd g + d • Multiplicative.toAdd h)
  rw [nsmul_add]

theorem radianPower_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (radianPower d) := by
  intro g
  let t : ℝ := Quotient.out (Multiplicative.toAdd g)
  refine ⟨Multiplicative.ofAdd ((t / (d : ℝ) : ℝ) : Radian),?_⟩
  apply Multiplicative.toAdd.injective
  change d • ((t / (d : ℝ) : ℝ) : Radian) = Multiplicative.toAdd g
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : (d : ℝ) * (t / (d : ℝ)) = t := by
    rw [mul_comm,div_mul_cancel₀ _ hdR]
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,ht]
  exact QuotientAddGroup.out_eq' (Multiplicative.toAdd g)

/-- Use the same actual weighted action, selected explicitly so the
original and effective actions do not share an implicit instance. -/
def weightedSMul (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) : Fin n → ℂ := by
  letI := weightedAction w
  exact g • z

theorem literal_weighted_support_orbit_invariant (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) :
    activeCoordinates (weightedSMul w g z) = activeCoordinates z := by
  classical
  ext i
  simp only [activeCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]
  change circlePhase (w i • Multiplicative.toAdd g) * z i ≠ 0 ↔ z i ≠ 0
  have hphase (a : Radian) : circlePhase a ≠ 0 := by
    refine QuotientAddGroup.induction_on a fun r ↦ ?_
    rw [circlePhase_cast]
    exact Complex.exp_ne_zero _
  rw [mul_ne_zero_iff]
  simp [hphase]

theorem original_action_factors_through_effective (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) :
    weightedSMul w g z =
      weightedSMul (effectiveWeights w) (radianPower (commonWeightGcd w) g) z := by
  funext i
  change circlePhase (w i • Multiplicative.toAdd g) * z i =
    circlePhase (effectiveWeights w i • (commonWeightGcd w • Multiplicative.toAdd g)) * z i
  have he : w i • Multiplicative.toAdd g =
      effectiveWeights w i • (commonWeightGcd w • Multiplicative.toAdd g) := by
    calc
      w i • Multiplicative.toAdd g =
          (commonWeightGcd w * effectiveWeights w i) • Multiplicative.toAdd g :=
        congrArg (fun k : ℕ ↦ k • Multiplicative.toAdd g) (weight_factor_exact w i)
      _ = effectiveWeights w i • (commonWeightGcd w • Multiplicative.toAdd g) := mul_nsmul _ _ _
  rw [he]

theorem literal_orbit_same_after_effectivization (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w)
    (x y : Fin n → ℂ) :
    (∃ g : RadianGroup, weightedSMul w g x = y) ↔
      ∃ g : RadianGroup, weightedSMul (effectiveWeights w) g x = y := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨radianPower (commonWeightGcd w) g,(original_action_factors_through_effective w g x).symm.trans hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨h,rfl⟩ := radianPower_surjective hd g
    exact ⟨h,(original_action_factors_through_effective w h x).trans hg⟩

/-- The action on the entire actual effective ambient coordinate space
has trivial global kernel. This does not remove the local stabilizers
on proper coordinate supports. -/
theorem actual_effective_global_kernel (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (g : RadianGroup) :
    (∀ z : Fin n → ℂ, weightedSMul (effectiveWeights w) g z = z) ↔ g = 1 := by
  constructor
  · intro hg
    let z : Fin n → ℂ := fun _ ↦ 1
    have hS : activeCoordinates z = Finset.univ := by
      classical
      ext i
      simp [activeCoordinates,z]
    have h := (actual_stabilizer_active_weight_gcd (effectiveWeights w) g z).1 (hg z)
    rw [activeWeightGcd,hS] at h
    change commonWeightGcd (effectiveWeights w) • Multiplicative.toAdd g = 0 at h
    rw [effectiveWeights_gcd_one w hd,one_nsmul] at h
    exact congrArg Multiplicative.ofAdd h
  · rintro rfl z
    letI := weightedAction (effectiveWeights w)
    exact one_smul RadianGroup z

/-- The ineffective kernel of the original action is exactly the
kernel of multiplication by the common divisor on the actual circle. -/
theorem actual_original_global_kernel (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (g : RadianGroup) :
    (∀ z : Fin n → ℂ, weightedSMul w g z = z) ↔ radianPower (commonWeightGcd w) g = 1 := by
  constructor
  · intro h
    apply (actual_effective_global_kernel w hd _).mp
    intro z
    exact (original_action_factors_through_effective w g z).symm.trans (h z)
  · intro h z
    exact (original_action_factors_through_effective w g z).trans
      ((actual_effective_global_kernel w hd _).mpr h z)

theorem original_moment_effective_scaling (w : Fin n → ℕ) (z : Fin n → ℂ) :
    momentValue w z = (commonWeightGcd w : ℝ) * momentValue (effectiveWeights w) z := by
  have h : (∑ i, (w i : ℝ) * ‖z i‖^2) =
      ∑ i, (commonWeightGcd w : ℝ) * ((effectiveWeights w i : ℝ) * ‖z i‖^2) := by
    apply Finset.sum_congr rfl
    intro i _
    have he : (w i : ℝ) = (commonWeightGcd w : ℝ) * (effectiveWeights w i : ℝ) := by
      exact_mod_cast weight_factor_exact w i
    rw [he,mul_assoc]
  unfold momentValue
  rw [h,← Finset.mul_sum]
  ring

/-- The actual effective stabilizer at every point of the original
negative level has the support order divided by the *global* kernel
order. This applies to each precise nonzero support. -/
theorem actual_effective_stabilizer_order (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < commonWeightGcd w) (z : Fin n → ℂ) (hz : momentValue w z < 0) :
    letI := weightedAction (effectiveWeights w)
    Nonempty (Fin (activeWeightGcd w z / commonWeightGcd w) ≃
      {g : RadianGroup // g • z = z}) := by
  letI := weightedAction (effectiveWeights w)
  have hdR : (0 : ℝ) < (commonWeightGcd w : ℝ) := by exact_mod_cast hd
  have hMul : (commonWeightGcd w : ℝ) * momentValue (effectiveWeights w) z < 0 := by
    rw [← original_moment_effective_scaling]
    exact hz
  have he : momentValue (effectiveWeights w) z < 0 :=
    lt_of_not_ge fun hp ↦ not_lt_of_ge (mul_nonneg hdR.le hp) hMul
  rw [← active_effective_order_ratio w hd z]
  exact actual_stabilizer_equiv_finite_gcd (effectiveWeights w) (effectiveWeights_pos w hw) z he

/-- Identity on the actual vectors identifies the original level
with the correctly rescaled effective moment level. -/
def scaleEffectiveLevel (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (ξ : ℝ) :
    WeightedLevel w ξ ≃ₜ WeightedLevel (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ)) := by
  refine (Homeomorph.refl (Fin n → ℂ)).subtype ?_
  intro x
  change momentValue w x = ξ ↔
    momentValue (effectiveWeights w) x = ξ / (commonWeightGcd w : ℝ)
  rw [original_moment_effective_scaling]
  have hdR : (commonWeightGcd w : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_comm,eq_div_iff hdR]

private theorem level_both_orbits (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (ξ : ℝ)
    (x y : WeightedLevel w ξ) :
    (letI := circleLevelAction w ξ;
      MulAction.orbitRel RadianGroup (WeightedLevel w ξ) x y) ↔
    (letI := circleLevelAction (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ));
      MulAction.orbitRel RadianGroup (WeightedLevel (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ)))
        (scaleEffectiveLevel w hd ξ x) (scaleEffectiveLevel w hd ξ y)) := by
  letI := circleLevelAction w ξ
  letI := circleLevelAction (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ))
  rw [MulAction.orbitRel_apply,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,hg⟩
    have hg' : weightedSMul w g y.val = x.val := congrArg Subtype.val hg
    obtain ⟨k,hk⟩ := (literal_orbit_same_after_effectivization w hd y.val x.val).1 ⟨g,hg'⟩
    exact ⟨k,Subtype.ext hk⟩
  · rintro ⟨g,hg⟩
    have hg' : weightedSMul (effectiveWeights w) g y.val = x.val := congrArg Subtype.val hg
    obtain ⟨k,hk⟩ := (literal_orbit_same_after_effectivization w hd y.val x.val).2 ⟨g,hg'⟩
    exact ⟨k,Subtype.ext hk⟩

/-- The two actual circle reductions have the same orbit topology,
via the same ambient representatives with the exact signed level
rescaled. No smooth orbifold comparison is asserted. -/
def original_effective_reduced_homeomorphism (w : Fin n → ℕ) (hd : 0 < commonWeightGcd w) (ξ : ℝ) :
    CircleReducedQuotient w ξ ≃ₜ
      CircleReducedQuotient (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ)) := by
  let e := scaleEffectiveLevel w hd ξ
  letI := circleLevelAction w ξ
  letI := circleLevelAction (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ))
  have hf : ∀ x y, MulAction.orbitRel RadianGroup (WeightedLevel w ξ) x y →
      MulAction.orbitRel RadianGroup (WeightedLevel (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ)))
        (e x) (e y) := fun x y ↦ (level_both_orbits w hd ξ x y).1
  have hg : ∀ x y, MulAction.orbitRel RadianGroup
      (WeightedLevel (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ))) x y →
      MulAction.orbitRel RadianGroup (WeightedLevel w ξ) (e.symm x) (e.symm y) := by
    intro x y h
    apply (level_both_orbits w hd ξ (e.symm x) (e.symm y)).2
    change MulAction.orbitRel RadianGroup _ (e (e.symm x)) (e (e.symm y))
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact h
  refine {
    toEquiv := {
      toFun := Quotient.map e hf
      invFun := Quotient.map e.symm hg
      left_inv := ?_
      right_inv := ?_ }
    continuous_toFun := continuous_quot_map hf e.continuous
    continuous_invFun := continuous_quot_map hg e.symm.continuous }
  · intro x
    refine Quotient.inductionOn x fun z ↦ ?_
    exact congrArg (circleQuotientMk w ξ) (e.symm_apply_apply z)
  · intro x
    refine Quotient.inductionOn x fun z ↦ ?_
    exact congrArg (circleQuotientMk (effectiveWeights w) (ξ / (commonWeightGcd w : ℝ)))
      (e.apply_symm_apply z)

#print axioms effectiveWeights_gcd_one
#print axioms active_effective_order_ratio
#print axioms original_action_factors_through_effective
#print axioms actual_effective_global_kernel
#print axioms actual_original_global_kernel
#print axioms literal_weighted_support_orbit_invariant
#print axioms actual_effective_stabilizer_order
#print axioms original_effective_reduced_homeomorphism
end CannasHarness.Chapter24EffectiveWeightedProjectivization
