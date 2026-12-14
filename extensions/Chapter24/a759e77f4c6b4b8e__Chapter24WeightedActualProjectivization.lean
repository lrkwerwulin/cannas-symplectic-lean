import CannasHarness.Chapter24WeightedContinuousNormalization
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Cannas §24.5: for positive integral weights the actual quotient
of nonzero complex coordinates by the actual weighted complex units
is homeomorphic to the actual weighted-circle quotient of any
specified negative quadratic moment level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set
open scoped Topology

namespace CannasHarness.Chapter24WeightedActualProjectivization
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization
  Chapter24WeightedContinuousNormalization

variable {n : ℕ}

/-- The actual coordinate formula for dilation by a complex unit. -/
def complexWeightedScale (w : Fin n → ℕ) (c : ℂˣ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ c.val ^ w i * z i

private theorem complexWeightedScale_one (w : Fin n → ℕ) (z : Fin n → ℂ) :
    complexWeightedScale w 1 z = z := by
  funext i
  change ((1 : ℂˣ).val)^w i * z i = z i
  simp

private theorem complexWeightedScale_mul (w : Fin n → ℕ) (c d : ℂˣ) (z : Fin n → ℂ) :
    complexWeightedScale w (c * d) z = complexWeightedScale w c (complexWeightedScale w d z) := by
  funext i
  change (c.val * d.val)^w i * z i = c.val^w i * (d.val^w i * z i)
  rw [mul_pow,mul_assoc]

/-- The actual weighted action by nonzero complex numbers.
Use its explicit operation rather than the unrelated stock
unweighted scaling instance. -/
@[reducible] def complexWeightedAction (w : Fin n → ℕ) : MulAction ℂˣ (Fin n → ℂ) where
  smul := complexWeightedScale w
  one_smul := complexWeightedScale_one w
  mul_smul := complexWeightedScale_mul w

private theorem complexWeighted_nonzero (w : Fin n → ℕ) (c : ℂˣ) (z : NonzeroVector n) :
    complexWeightedScale w c z.val ≠ 0 := by
  intro h
  apply z.property
  funext i
  have he := congrFun h i
  change c.val ^ w i * z.val i = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (Units.ne_zero c))

@[reducible] def complexNonzeroAction (w : Fin n → ℕ) : MulAction ℂˣ (NonzeroVector n) where
  smul c z := ⟨complexWeightedScale w c z.val,complexWeighted_nonzero w c z⟩
  one_smul z := Subtype.ext (complexWeightedScale_one w z.val)
  mul_smul c d z := Subtype.ext (complexWeightedScale_mul w c d z.val)

abbrev WeightedLevel (w : Fin n → ℕ) (ξ : ℝ) := {z : Fin n → ℂ // momentValue w z = ξ}

@[reducible] def circleLevelAction (w : Fin n → ℕ) (ξ : ℝ) :
    MulAction RadianGroup (WeightedLevel w ξ) := by
  letI := weightedAction w
  exact {
    smul := fun g z ↦ ⟨g • z.val,(momentValue_original_action_invariant w g z.val).trans z.property⟩
    one_smul := fun z ↦ Subtype.ext (one_smul RadianGroup z.val)
    mul_smul := fun g h z ↦ Subtype.ext (mul_smul g h z.val) }

abbrev ComplexProjectiveQuotient (w : Fin n → ℕ) := letI := complexNonzeroAction w
  Quotient (MulAction.orbitRel ℂˣ (NonzeroVector n))

abbrev CircleReducedQuotient (w : Fin n → ℕ) (ξ : ℝ) := letI := circleLevelAction w ξ
  Quotient (MulAction.orbitRel RadianGroup (WeightedLevel w ξ))

def complexQuotientMk (w : Fin n → ℕ) (z : NonzeroVector n) : ComplexProjectiveQuotient w := by
  letI := complexNonzeroAction w
  exact Quotient.mk (MulAction.orbitRel ℂˣ (NonzeroVector n)) z

def circleQuotientMk (w : Fin n → ℕ) (ξ : ℝ) (z : WeightedLevel w ξ) : CircleReducedQuotient w ξ := by
  letI := circleLevelAction w ξ
  exact Quotient.mk (MulAction.orbitRel RadianGroup (WeightedLevel w ξ)) z

def levelInNonzero (w : Fin n → ℕ) (ξ : ℝ) (hξ : ξ < 0) :
    WeightedLevel w ξ → NonzeroVector n := fun z ↦ ⟨z.val,by
  intro hz
  have hv := z.property
  rw [hz,signed_moment_zero_vector] at hv
  exact hξ.ne' hv⟩

theorem levelInNonzero_continuous (w : Fin n → ℕ) (ξ : ℝ) (hξ : ξ < 0) :
    Continuous (levelInNonzero w ξ hξ) := continuous_subtype_val.subtype_mk _

private theorem phase_nsmul (k : ℕ) (g : Radian) :
    circlePhase (k • g) = circlePhase g ^ k := by
  refine QuotientAddGroup.induction_on g fun t ↦ ?_
  change circlePhase (k • (t : Radian)) = circlePhase (t : Radian) ^ k
  rw [← AddCircle.coe_nsmul,circlePhase_cast,circlePhase_cast,nsmul_eq_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_ne_zero (g : Radian) : circlePhase g ≠ 0 := by
  refine QuotientAddGroup.induction_on g fun t ↦ ?_
  rw [circlePhase_cast]
  exact Complex.exp_ne_zero _

/-- Each actual weighted complex unit action is a positive weighted
real dilation followed by the actual weighted circle rotation. -/
theorem original_complex_action_radial_and_circle (w : Fin n → ℕ) (u : ℂˣ) (z : Fin n → ℂ) :
    letI := weightedAction w
    ∃ r : ℝ, 0 < r ∧ ∃ g : RadianGroup, complexWeightedScale w u z = g • radialScale w r z := by
  letI := weightedAction w
  let r := ‖(u.val : ℂ)‖
  let g : RadianGroup := Multiplicative.ofAdd (Complex.arg u.val : Radian)
  have hArg : (u.val : ℂ) = (r : ℂ) * circlePhase (Multiplicative.toAdd g) := by
    change u.val = (r : ℂ) * circlePhase (Complex.arg u.val : Radian)
    rw [circlePhase_cast]
    exact (Complex.norm_mul_exp_arg_mul_I u.val).symm
  refine ⟨r,norm_pos_iff.mpr (Units.ne_zero u),g,?_⟩
  funext i
  change u.val ^ w i * z i = circlePhase (w i • Multiplicative.toAdd g) * ((r : ℂ)^w i * z i)
  rw [hArg,mul_pow,phase_nsmul]
  ring

private theorem circle_action_as_complex_unit (w : Fin n → ℕ) (g : RadianGroup)
    (z : Fin n → ℂ) :
    letI := weightedAction w
    ∃ c : ℂˣ, complexWeightedScale w c z = g • z := by
  letI := weightedAction w
  let c : ℂˣ := Units.mk0 (circlePhase (Multiplicative.toAdd g)) (phase_ne_zero _)
  refine ⟨c,?_⟩
  funext i
  change circlePhase (Multiplicative.toAdd g) ^ w i * z i =
    circlePhase (w i • Multiplicative.toAdd g) * z i
  rw [phase_nsmul]

private theorem normalizeOnComplexOrbit (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (ξ : ℝ) (hξ : ξ < 0) (a b : NonzeroVector n)
    (h : letI := complexNonzeroAction w; MulAction.orbitRel ℂˣ (NonzeroVector n) a b) :
    circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ a) =
      circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ b) := by
  letI := complexNonzeroAction w
  letI := circleLevelAction w ξ
  letI := weightedAction w
  obtain ⟨c,hc⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  obtain ⟨r,hr,g,hg⟩ := original_complex_action_radial_and_circle w c b.val
  have he : fixedLevelInput ξ hξ a =
      circleInput w g (dilationInput w r hr (fixedLevelInput ξ hξ b)) :=
    Subtype.ext (Prod.ext rfl ((congrArg Subtype.val hc).symm.trans hg))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨g,Subtype.ext ?_⟩
  change g • normalizedVector w hw (fixedLevelInput ξ hξ b) =
    normalizedVector w hw (fixedLevelInput ξ hξ a)
  rw [he,actual_normalizedVector_circle_equivariant,actual_normalizedVector_positive_dilation_invariant]

private theorem includeOnCircleOrbit (w : Fin n → ℕ) (ξ : ℝ) (hξ : ξ < 0)
    (a b : WeightedLevel w ξ)
    (h : letI := circleLevelAction w ξ; MulAction.orbitRel RadianGroup (WeightedLevel w ξ) a b) :
    complexQuotientMk w (levelInNonzero w ξ hξ a) =
      complexQuotientMk w (levelInNonzero w ξ hξ b) := by
  letI := complexNonzeroAction w
  letI := circleLevelAction w ξ
  letI := weightedAction w
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  obtain ⟨c,hc⟩ := circle_action_as_complex_unit w g b.val
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨c,Subtype.ext (hc.trans (congrArg Subtype.val hg))⟩))

def projectivizationToReduction (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) :
    ComplexProjectiveQuotient w → CircleReducedQuotient w ξ := by
  letI := complexNonzeroAction w
  exact Quotient.lift (fun z ↦ circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ z))
    (normalizeOnComplexOrbit w hw ξ hξ)

def reductionToProjectivization (w : Fin n → ℕ) (ξ : ℝ) (hξ : ξ < 0) :
    CircleReducedQuotient w ξ → ComplexProjectiveQuotient w := by
  letI := circleLevelAction w ξ
  exact Quotient.lift (fun z ↦ complexQuotientMk w (levelInNonzero w ξ hξ z))
    (includeOnCircleOrbit w ξ hξ)

/-- Both genuine orbit quotients carry their original quotient topology.
Actual normalization and level inclusion induce mutually inverse
continuous maps, with no assumed continuity of the complex argument. -/
def weightedProjectivization_homeomorph_original_circle_reduction
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) :
    ComplexProjectiveQuotient w ≃ₜ CircleReducedQuotient w ξ := by
  letI := complexNonzeroAction w
  letI := circleLevelAction w ξ
  refine {
    toEquiv := {
      toFun := projectivizationToReduction w hw ξ hξ
      invFun := reductionToProjectivization w ξ hξ
      left_inv := ?_
      right_inv := ?_ }
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro q
    refine Quotient.inductionOn q fun z ↦ ?_
    change complexQuotientMk w (levelInNonzero w ξ hξ (normalizeToLevel w hw ξ hξ z)) =
      complexQuotientMk w z
    let p := fixedLevelInput ξ hξ z
    let r := positiveRadius w hw p
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (positiveRadius_spec w hw p).1.ne'
    let u : ℂˣ := Units.mk0 (r : ℂ) hr
    refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨u,?_⟩))
    exact Subtype.ext rfl
  · intro q
    refine Quotient.inductionOn q fun z ↦ ?_
    change circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ (levelInNonzero w ξ hξ z)) =
      circleQuotientMk w ξ z
    exact congrArg (circleQuotientMk w ξ) (Subtype.ext
      (normalize_eq_self_on_level w hw (fixedLevelInput ξ hξ (levelInNonzero w ξ hξ z)) z.property))
  · exact ((show Continuous (circleQuotientMk w ξ) from continuous_quot_mk).comp
      (normalizeToLevel_continuous w hw ξ hξ)).quotient_lift (normalizeOnComplexOrbit w hw ξ hξ)
  · exact ((show Continuous (complexQuotientMk w) from continuous_quot_mk).comp
      (levelInNonzero_continuous w ξ hξ)).quotient_lift (includeOnCircleOrbit w ξ hξ)

theorem weightedProjectivization_homeomorph_on_representative
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) (z : NonzeroVector n) :
    weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ
      (complexQuotientMk w z) = circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ z) := rfl

#print axioms original_complex_action_radial_and_circle
#print axioms weightedProjectivization_homeomorph_original_circle_reduction
#print axioms weightedProjectivization_homeomorph_on_representative
end CannasHarness.Chapter24WeightedActualProjectivization
