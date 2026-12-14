import CannasHarness.Chapter22ActualCirclePeriodicDescent

/-! The periodic criterion at the level of genuine complete flows, with
the original left contraction for the symplectic restriction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Function Manifold
open scoped ContDiff Manifold Real
namespace CannasHarness.Smooth.Ch22Periodic
open Ch21RealAction Ch18ActualFlowPreservation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (E M) in
abbrev ReturningFields :=
  {X : CompleteFields E M // ∀ x : M, solution X (2*π) x = x}

theorem flow_period_iff (X : CompleteFields E M) :
    (∀ x : M, solution X (2*π) x = x) ↔
      atTime (flow_action X) (2*π) = atTime (flow_action X) 0 := by
  constructor
  · intro h
    exact Diffeomorph.ext fun x => (h x).trans (solution_zero X x).symm
  · intro h x
    exact (congrArg (fun f : Diffeomorph IM IM M M ∞ => f x) h).trans (solution_zero X x)

variable (E M) in
def fieldsToCircle : ReturningFields E M ≃ CircleActions E M :=
  ((complete_field_action_equiv E M).subtypeEquiv flow_period_iff).trans (circleEquiv E M).symm

theorem fieldsToCircle_exp (X : ReturningFields E M) (t : ℝ) (x : M) :
    (fieldsToCircle E M X).val (Circle.exp t) x = solution X.val t x := by
  let A : PeriodicActions E M := ⟨flow_action X.val,(flow_period_iff X.val).mp X.property⟩
  exact congrArg (fun f : Diffeomorph IM IM M M ∞ => f x) (descend_exp A t)

theorem fieldsToCircle_generator (B : CircleActions E M) (x : M) :
    ((fieldsToCircle E M).symm B).val.val x =
      mfderiv IR IM (fun t => B.val (Circle.exp t) x) 0 (1:ℝ) := rfl

theorem unique_circle_of_returning_field (X : CompleteFields E M) :
    (∃! B : CircleActions E M, ∀ x,
      IsMIntegralCurve (I := IM) (fun t => B.val (Circle.exp t) x) X.val) ↔
    ∀ x : M, solution X (2*π) x = x := by
  have he : ∀ B : CircleActions E M, ∀ x,
      (fun t => B.val (Circle.exp t) x) 0 = x := fun B x => atTime_zero (via_exp B) x
  have hsol (B : CircleActions E M)
      (hB : ∀ x, IsMIntegralCurve (I := IM) (fun t => B.val (Circle.exp t) x) X.val)
      (x : M) (t : ℝ) :
      solution X t x = B.val (Circle.exp t) x :=
    solution_unique X x _ (he B x) (hB x) t
  constructor
  · rintro ⟨B,hB,_⟩ x
    rw [hsol B hB,Circle.exp_two_pi,map_one]
    rfl
  · intro hx
    let Y : ReturningFields E M := ⟨X,hx⟩
    refine ⟨fieldsToCircle E M Y,?_,?_⟩
    · intro x
      simp_rw [fieldsToCircle_exp]
      exact solution_integral X x
    · intro B hB
      apply Subtype.ext
      apply MonoidHom.ext
      intro z
      obtain ⟨t,rfl⟩ := Circle.exp_surjective z
      apply Diffeomorph.ext
      intro x
      exact (hsol B hB x t).symm.trans (fieldsToCircle_exp Y t x).symm

variable (w : SymplecticForm E M)

theorem symplectic_periodic_field_iff (X : ReturningFields E M) :
    Form.IsClosed (actualOriginalLeftContraction w X.val.val) ↔
      ∀ z : Circle, Form.pullback (E := E) ((fieldsToCircle E M X).val z) w.form = w.form := by
  rw [← complete_symplectic_flow_iff_closed w X.val]
  have h (t : ℝ) : ⇑((fieldsToCircle E M X).val (Circle.exp t)) = solution X.val t :=
    funext (fieldsToCircle_exp X t)
  constructor
  · intro ht z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    rw [h]
    exact ht t
  · intro hz t
    rw [← h]
    exact hz _

def symplectic_fields_to_circle :
    {X : ReturningFields E M // Form.IsClosed (actualOriginalLeftContraction w X.val.val)} ≃
    {B : CircleActions E M // ∀ z, Form.pullback (E := E) (B.val z) w.form = w.form} :=
  (fieldsToCircle E M).subtypeEquiv (symplectic_periodic_field_iff w)

theorem symplectic_fields_to_circle_integral
    (X : {X : ReturningFields E M // Form.IsClosed (actualOriginalLeftContraction w X.val.val)})
    (x : M) :
    IsMIntegralCurve (I := IM)
      (fun t => (symplectic_fields_to_circle w X).val.val (Circle.exp t) x) X.val.val.val := by
  change IsMIntegralCurve (I := IM)
    (fun t => (fieldsToCircle E M X.val).val (Circle.exp t) x) X.val.val.val
  simp_rw [fieldsToCircle_exp]
  exact solution_integral X.val.val x

#print axioms flow_period_iff
#print axioms fieldsToCircle
#print axioms fieldsToCircle_exp
#print axioms fieldsToCircle_generator
#print axioms unique_circle_of_returning_field
#print axioms symplectic_periodic_field_iff
#print axioms symplectic_fields_to_circle
#print axioms symplectic_fields_to_circle_integral
end CannasHarness.Smooth.Ch22Periodic
