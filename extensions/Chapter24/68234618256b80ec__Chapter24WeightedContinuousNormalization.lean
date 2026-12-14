import CannasHarness.Chapter24WeightedRadialNormalization

/-! Cannas §24.5: continuity of the uniquely selected true positive
weighted radial normalization in the nonzero vector and negative
level. The same normalized point is equivariant under the author's
actual weighted circle, and invariant under positive weight dilation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace CannasHarness.Chapter24WeightedContinuousNormalization
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization

variable {n : ℕ}

abbrev NegativeNonzeroInput (n : ℕ) := {p : ℝ × (Fin n → ℂ) // p.1 < 0 ∧ p.2 ≠ 0}
abbrev NonzeroVector (n : ℕ) := {z : Fin n → ℂ // z ≠ 0}

private theorem exists_positiveRadius (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (p : NegativeNonzeroInput n) :
    ∃ r : ℝ, 0 < r ∧ momentValue w (radialScale w r p.val.2) = p.val.1 :=
  (original_weighted_unique_positive_radius w hw p.val.2 p.property.2 p.property.1).exists

def positiveRadius (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n) : ℝ :=
  Classical.choose (exists_positiveRadius w hw p)

theorem positiveRadius_spec (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n) :
    0 < positiveRadius w hw p ∧
      momentValue w (radialScale w (positiveRadius w hw p) p.val.2) = p.val.1 :=
  Classical.choose_spec (exists_positiveRadius w hw p)

theorem radius_eq_of_spec (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (p : NegativeNonzeroInput n) {r : ℝ} (hr : 0 < r)
    (he : momentValue w (radialScale w r p.val.2) = p.val.1) :
    r = positiveRadius w hw p :=
  (original_weighted_unique_positive_radius w hw p.val.2 p.property.2 p.property.1).unique
    ⟨hr,he⟩ (positiveRadius_spec w hw p)

theorem radius_at_exact_energy (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n) :
    radialEnergy w p.val.2 (positiveRadius w hw p) = -2*p.val.1 := by
  have h := (positiveRadius_spec w hw p).2
  rw [signed_moment_radial w p.val.2 (positiveRadius_spec w hw p).1.le] at h
  linarith

private theorem energy_fixedRadius_continuous (w : Fin n → ℕ) (r : ℝ) :
    Continuous (fun p : NegativeNonzeroInput n ↦ radialEnergy w p.val.2 r) := by
  have hz : Continuous (fun p : NegativeNonzeroInput n ↦ p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  change Continuous (fun p : NegativeNonzeroInput n ↦
    ∑ i, ((w i : ℝ) * ‖p.val.2 i‖ ^ 2) * r ^ (w i * 2))
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul (((continuous_apply i).comp hz).norm.pow 2)).mul continuous_const

private theorem targetEnergy_continuous :
    Continuous (fun p : NegativeNonzeroInput n ↦ -2*p.val.1) :=
  continuous_const.mul (continuous_fst.comp continuous_subtype_val)

/-- Strict energy inequalities at two fixed real radii persist in
the original joint parameter topology and trap the unique radius. -/
theorem actual_positiveRadius_joint_continuous (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    Continuous (positiveRadius w hw : NegativeNonzeroInput n → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro p
  apply tendsto_order.2
  constructor
  · intro b hb
    let a : ℝ := max 0 b
    have ha : 0 ≤ a := le_max_left _ _
    have har : a < positiveRadius w hw p := max_lt (positiveRadius_spec w hw p).1 hb
    have he : radialEnergy w p.val.2 a < -2*p.val.1 := by
      rw [← radius_at_exact_energy w hw p]
      exact radialEnergy_strictMonoOn w hw p.val.2 p.property.2 (mem_Ici.mpr ha)
        (mem_Ici.mpr (positiveRadius_spec w hw p).1.le) har
    have hnear := (energy_fixedRadius_continuous (n := n) w a).continuousAt.eventually_lt
      targetEnergy_continuous.continuousAt he
    filter_upwards [hnear] with q hq
    have har' : a < positiveRadius w hw q := by
      by_contra! hle
      have hM := (radialEnergy_strictMonoOn w hw q.val.2 q.property.2).monotoneOn
        (mem_Ici.mpr (positiveRadius_spec w hw q).1.le) (mem_Ici.mpr ha) hle
      rw [radius_at_exact_energy] at hM
      exact (not_lt_of_ge hM) hq
    exact (le_max_right _ _).trans_lt har'
  · intro b hb
    have hbp : 0 < b := (positiveRadius_spec w hw p).1.trans hb
    have he : -2*p.val.1 < radialEnergy w p.val.2 b := by
      rw [← radius_at_exact_energy w hw p]
      exact radialEnergy_strictMonoOn w hw p.val.2 p.property.2
        (mem_Ici.mpr (positiveRadius_spec w hw p).1.le) (mem_Ici.mpr hbp.le) hb
    have hnear := targetEnergy_continuous.continuousAt.eventually_lt
      (energy_fixedRadius_continuous (n := n) w b).continuousAt he
    filter_upwards [hnear] with q hq
    by_contra! hle
    have hM := (radialEnergy_strictMonoOn w hw q.val.2 q.property.2).monotoneOn
      (mem_Ici.mpr hbp.le) (mem_Ici.mpr (positiveRadius_spec w hw q).1.le) hle
    rw [radius_at_exact_energy] at hM
    exact (not_lt_of_ge hM) hq

def normalizedVector (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n) : Fin n → ℂ :=
  radialScale w (positiveRadius w hw p) p.val.2

theorem actual_normalizedVector_joint_continuous (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    Continuous (normalizedVector w hw : NegativeNonzeroInput n → Fin n → ℂ) :=
  (radialScale_continuous w).comp ((actual_positiveRadius_joint_continuous w hw).prodMk
    (continuous_snd.comp continuous_subtype_val))

theorem normalizedVector_level (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n) :
    momentValue w (normalizedVector w hw p) = p.val.1 :=
  (positiveRadius_spec w hw p).2

theorem normalize_eq_self_on_level (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : NegativeNonzeroInput n)
    (h : momentValue w p.val.2 = p.val.1) :
    normalizedVector w hw p = p.val.2 := by
  have h₁ := radius_eq_of_spec w hw p (r := 1) zero_lt_one (by rw [radialScale_one]; exact h)
  rw [normalizedVector,← h₁,radialScale_one]

def fixedLevelInput (ξ : ℝ) (hξ : ξ < 0) (z : NonzeroVector n) : NegativeNonzeroInput n :=
  ⟨(ξ,z.val),hξ,z.property⟩

def normalizeToLevel (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (ξ : ℝ) (hξ : ξ < 0) (z : NonzeroVector n) : {v : Fin n → ℂ // momentValue w v = ξ} :=
  ⟨normalizedVector w hw (fixedLevelInput ξ hξ z),normalizedVector_level w hw _⟩

theorem normalizeToLevel_continuous (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) :
    Continuous (normalizeToLevel w hw ξ hξ : NonzeroVector n → {v : Fin n → ℂ // momentValue w v = ξ}) := by
  have h : Continuous (fixedLevelInput ξ hξ : NonzeroVector n → NegativeNonzeroInput n) :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  exact ((actual_normalizedVector_joint_continuous w hw).comp h).subtype_mk _

theorem radialScale_weightedCircle_commute (w : Fin n → ℕ) (r : ℝ)
    (g : RadianGroup) (z : Fin n → ℂ) :
    letI := weightedAction w
    radialScale w r (g • z) = g • radialScale w r z := by
  letI := weightedAction w
  funext i
  change (↑r : ℂ)^w i * (circlePhase (w i • Multiplicative.toAdd g) * z i) =
    circlePhase (w i • Multiplicative.toAdd g) * ((↑r : ℂ)^w i * z i)
  ring

private theorem weightedCircle_preserves_nonzero (w : Fin n → ℕ) (g : RadianGroup)
    (z : Fin n → ℂ) (hz : z ≠ 0) :
    letI := weightedAction w
    g • z ≠ 0 := by
  letI := weightedAction w
  intro h
  have hz0 : g⁻¹ • (0 : Fin n → ℂ) = 0 := by
    funext i
    change circlePhase (w i • Multiplicative.toAdd g⁻¹) * 0 = 0
    simp
  have he := congrArg (fun v : Fin n → ℂ ↦ g⁻¹ • v) h
  rw [inv_smul_smul,hz0] at he
  exact hz he

def circleInput (w : Fin n → ℕ) (g : RadianGroup) (p : NegativeNonzeroInput n) :
    NegativeNonzeroInput n := by
  letI := weightedAction w
  exact ⟨(p.val.1,g • p.val.2),p.property.1,weightedCircle_preserves_nonzero w g p.val.2 p.property.2⟩

theorem actual_positiveRadius_circle_invariant (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (g : RadianGroup) (p : NegativeNonzeroInput n) :
    positiveRadius w hw (circleInput w g p) = positiveRadius w hw p := by
  letI := weightedAction w
  symm
  refine radius_eq_of_spec w hw (circleInput w g p) (positiveRadius_spec w hw p).1 ?_
  change momentValue w (radialScale w (positiveRadius w hw p) (g • p.val.2)) = p.val.1
  rw [radialScale_weightedCircle_commute,momentValue_original_action_invariant]
  exact (positiveRadius_spec w hw p).2

theorem actual_normalizedVector_circle_equivariant (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (g : RadianGroup) (p : NegativeNonzeroInput n) :
    letI := weightedAction w
    normalizedVector w hw (circleInput w g p) = g • normalizedVector w hw p := by
  letI := weightedAction w
  unfold normalizedVector
  rw [actual_positiveRadius_circle_invariant]
  exact radialScale_weightedCircle_commute w _ g p.val.2

private theorem dilation_preserves_nonzero (w : Fin n → ℕ) {r : ℝ}
    (hr : 0 < r) (z : Fin n → ℂ) (hz : z ≠ 0) : radialScale w r z ≠ 0 := by
  intro h
  apply hz
  rw [← radialScale_inverse_positive w hr z,h,radialScale_zero_vector]

def dilationInput (w : Fin n → ℕ) (r : ℝ) (hr : 0 < r) (p : NegativeNonzeroInput n) :
    NegativeNonzeroInput n :=
  ⟨(p.val.1,radialScale w r p.val.2),p.property.1,dilation_preserves_nonzero w hr p.val.2 p.property.2⟩

theorem actual_normalizedVector_positive_dilation_invariant (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (r : ℝ) (hr : 0 < r) (p : NegativeNonzeroInput n) :
    normalizedVector w hw (dilationInput w r hr p) = normalizedVector w hw p := by
  let q := dilationInput w r hr p
  have hP : 0 < positiveRadius w hw q * r :=
    mul_pos (positiveRadius_spec w hw q).1 hr
  have hQ : momentValue w (radialScale w (positiveRadius w hw q * r) p.val.2) = p.val.1 := by
    rw [radialScale_mul]
    exact (positiveRadius_spec w hw q).2
  unfold normalizedVector
  change radialScale w (positiveRadius w hw q) (radialScale w r p.val.2) = _
  rw [← radialScale_mul,radius_eq_of_spec w hw p hP hQ]

#print axioms actual_positiveRadius_joint_continuous
#print axioms actual_normalizedVector_joint_continuous
#print axioms normalizeToLevel_continuous
#print axioms actual_normalizedVector_circle_equivariant
#print axioms actual_normalizedVector_positive_dilation_invariant
end CannasHarness.Chapter24WeightedContinuousNormalization
