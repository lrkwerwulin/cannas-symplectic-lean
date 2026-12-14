import CannasHarness.Chapter24WeightedActualProjectivization
import Mathlib.Topology.Maps.Proper.Basic

/-! Cannas da Silva §24.5: the actual weighted negative-level circle
quotient and the actual positive-weight complex projectivization
are Hausdorff and second countable, including ineffective actions.
The closed orbit relation is projected from the actual circle action
equation over a compact factor; no assumed proper-action theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedQuotientTopology

open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization
  Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization

variable {n : ℕ}

/-- Continuity of the actual radian phase, using its unchanged real
representatives and the original AddCircle quotient map. -/
theorem actualRadianPhase_continuous : Continuous circlePhase := by
  have hπ : IsQuotientMap (fun t : ℝ => (t : Radian)) := isQuotientMap_quotient_mk'
  have h : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.mul continuous_const).cexp
  have he : (circlePhase ∘ (fun t : ℝ => (t : Radian))) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := funext circlePhase_cast
  exact hπ.continuous_iff.mpr (he.symm ▸ h)

private theorem continuous_litRadian_nsmul (k : ℕ) :
    Continuous (fun t : Radian => k • t) := by
  induction k with
  | zero => simpa only [zero_nsmul] using (continuous_const : Continuous (fun _ : Radian => (0 : Radian)))
  | succ k hk =>
      have he : (fun t : Radian => (k+1) • t) = (fun t : Radian => k • t + t) :=
        funext fun t => succ_nsmul t k
      rw [he]
      exact hk.add continuous_id

theorem actualWeightedCircleLevelAction_continuous (w : Fin n → ℕ) (ξ : ℝ) :
    Continuous (fun p : RadianGroup × WeightedLevel w ξ =>
      (circleLevelAction w ξ).toSMul.smul p.1 p.2) := by
  have h : Continuous (fun p : RadianGroup × WeightedLevel w ξ =>
      fun k : Fin n => circlePhase (w k • Multiplicative.toAdd p.1) * p.2.val k) := by
    apply continuous_pi
    intro k
    have hπ₁ : Continuous (fun p : RadianGroup × WeightedLevel w ξ =>
        Multiplicative.toAdd p.1) := by
      change Continuous (Prod.fst : RadianGroup × WeightedLevel w ξ → RadianGroup)
      exact continuous_fst
    have h₁ : Continuous (fun p : RadianGroup × WeightedLevel w ξ =>
        circlePhase (w k • Multiplicative.toAdd p.1)) :=
      actualRadianPhase_continuous.comp ((continuous_litRadian_nsmul (w k)).comp hπ₁)
    have h₂ : Continuous (fun p : RadianGroup × WeightedLevel w ξ => p.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    exact h₁.mul h₂
  exact h.subtype_mk _

theorem actualWeightedCircleQuotient_open (w : Fin n → ℕ) (ξ : ℝ) :
    IsOpenQuotientMap (circleQuotientMk w ξ) := by
  letI := circleLevelAction w ξ
  letI : SMul RadianGroup (WeightedLevel w ξ) := (circleLevelAction w ξ).toSMul
  letI : ContinuousSMul RadianGroup (WeightedLevel w ξ) :=
    ⟨actualWeightedCircleLevelAction_continuous w ξ⟩
  exact MulAction.isOpenQuotientMap_quotientMk (Γ := RadianGroup) (T := WeightedLevel w ξ)

private theorem closedOrbitKernel {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace G] [T2Space X]
    (hA : Continuous (fun p : G × X => p.1 • p.2)) :
    IsClosed {p : X × X |
      (Quotient.mk (MulAction.orbitRel G X) p.1) = Quotient.mk (MulAction.orbitRel G X) p.2} := by
  let V : Set (G × (X × X)) := {p | p.1 • p.2.2 = p.2.1}
  have hL : Continuous (fun p : G × (X × X) => p.1 • p.2.2) :=
    hA.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hR : Continuous (fun p : G × (X × X) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hV : IsClosed V := isClosed_eq hL hR
  have hImage : Prod.snd '' V =
      {p : X × X |
        (Quotient.mk (MulAction.orbitRel G X) p.1) = Quotient.mk (MulAction.orbitRel G X) p.2} := by
    ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨a.1,ha⟩))
    · intro hp
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hp))
      exact ⟨(g,p),hg,rfl⟩
  exact hImage ▸ (isClosedMap_snd_of_compactSpace V hV)

/-- The kernel relation of the literal orbit map is closed. Its
projection proof uses compactness of the original phase group, not
compactness of the level and not faithfulness of its action. -/
theorem actualWeightedCircleOrbitRelation_closed (w : Fin n → ℕ) (ξ : ℝ) :
    IsClosed {p : WeightedLevel w ξ × WeightedLevel w ξ |
      circleQuotientMk w ξ p.1 = circleQuotientMk w ξ p.2} := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace RadianGroup := inferInstance
  letI := circleLevelAction w ξ
  exact closedOrbitKernel (G := RadianGroup) (X := WeightedLevel w ξ)
    (actualWeightedCircleLevelAction_continuous w ξ)

theorem actualWeightedCircleReduced_t2Space (w : Fin n → ℕ) (ξ : ℝ) :
    T2Space (CircleReducedQuotient w ξ) :=
  (t2Space_iff_of_isOpenQuotientMap (actualWeightedCircleQuotient_open w ξ)).2
    (actualWeightedCircleOrbitRelation_closed w ξ)

theorem actualWeightedCircleReduced_secondCountable (w : Fin n → ℕ) (ξ : ℝ) :
    SecondCountableTopology (CircleReducedQuotient w ξ) :=
  (actualWeightedCircleQuotient_open w ξ).isQuotientMap.secondCountableTopology
    (actualWeightedCircleQuotient_open w ξ).isOpenMap

/-- The original complex-unit orbit map is open as a map from the
actual nonzero complex vectors, not a newly defined topology. -/
theorem actualWeightedProjectiveQuotient_open (w : Fin n → ℕ) :
    IsOpenQuotientMap (complexQuotientMk w) := by
  letI := complexNonzeroAction w
  letI : SMul ℂˣ (NonzeroVector n) := (complexNonzeroAction w).toSMul
  letI : ContinuousConstSMul ℂˣ (NonzeroVector n) := ⟨fun c => by
    have h : Continuous (fun z : NonzeroVector n => complexWeightedScale w c z.val) := by
      apply continuous_pi
      intro k
      exact continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)
    exact h.subtype_mk _⟩
  exact MulAction.isOpenQuotientMap_quotientMk (Γ := ℂˣ) (T := NonzeroVector n)

theorem actualWeightedProjectiveQuotient_secondCountable (w : Fin n → ℕ) :
    SecondCountableTopology (ComplexProjectiveQuotient w) :=
  (actualWeightedProjectiveQuotient_open w).isQuotientMap.secondCountableTopology
    (actualWeightedProjectiveQuotient_open w).isOpenMap

theorem actualWeightedProjectiveQuotient_t2Space (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (ξ : ℝ) (hξ : ξ < 0) : T2Space (ComplexProjectiveQuotient w) := by
  letI : T2Space (CircleReducedQuotient w ξ) := actualWeightedCircleReduced_t2Space w ξ
  exact (weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ).symm.t2Space

/-- For all weights equal to two, the genuine half-turn is a
nonidentity group element that fixes every point of the actual level.
The topological theorems above apply to this ineffective action. -/
theorem actualWeightedAllTwo_ineffective (n : ℕ) (ξ : ℝ) :
    ∃ g : RadianGroup, g ≠ 1 ∧
      ∀ z : WeightedLevel (fun _ : Fin n => 2) ξ,
        (circleLevelAction (fun _ : Fin n => 2) ξ).toSMul.smul g z = z := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : RadianGroup := Multiplicative.ofAdd (Real.pi : Radian)
  have hpIn : Real.pi ∈ Set.Ico 0 (2 * Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have hp : (Real.pi : Radian) ≠ 0 :=
    fun h => Real.pi_ne_zero ((AddCircle.coe_eq_zero_iff_of_mem_Ico hpIn).mp h)
  refine ⟨g,fun h => hp (congrArg Multiplicative.toAdd h),?_⟩
  intro z
  apply Subtype.ext
  funext k
  change ((weightedAction (fun _ : Fin n => 2)).toSMul.smul g z.val) k = z.val k
  have hAt := weightedAction_actual_radians (fun _ : Fin n => 2) Real.pi z.val k
  change ((weightedAction (fun _ : Fin n => 2)).toSMul.smul g z.val) k =
    Complex.exp ((((2 : ℝ) * Real.pi : ℝ) : ℂ)*Complex.I) * z.val k at hAt
  rw [hAt]
  push_cast
  rw [Complex.exp_two_pi_mul_I,one_mul]

#print axioms actualRadianPhase_continuous
#print axioms actualWeightedCircleLevelAction_continuous
#print axioms actualWeightedCircleQuotient_open
#print axioms actualWeightedCircleOrbitRelation_closed
#print axioms actualWeightedCircleReduced_t2Space
#print axioms actualWeightedCircleReduced_secondCountable
#print axioms actualWeightedProjectiveQuotient_open
#print axioms actualWeightedProjectiveQuotient_secondCountable
#print axioms actualWeightedProjectiveQuotient_t2Space
#print axioms actualWeightedAllTwo_ineffective

end CannasHarness.Chapter24ActualWeightedQuotientTopology
