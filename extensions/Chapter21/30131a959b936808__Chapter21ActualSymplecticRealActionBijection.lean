import CannasHarness.Chapter21ActualSmoothRealActionGenerator
import CannasHarness.Chapter18ActualLocalClosedCartanLieIdentity

/-! Cannas da Silva §21.4, p.129: restrict the actual smooth real-action
bijection to symplectic fields and symplectic actions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch21RealAction
open Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [T2Space M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (w : SymplecticForm E M)

theorem actual_complete_flow_on_univ (X : CompleteFields E M) :
    ActualOriginalLocalFlowOn X.val (fun z : ℝ × M => solution X z.1 z.2) univ univ :=
  ⟨isOpen_univ,isOpen_univ,mem_univ _,(solution_smooth X).contMDiffOn,
    fun x _ => solution_zero X x, fun t _ x _ => solution_integral X x t⟩

theorem complete_symplectic_flow_iff_closed (X : CompleteFields E M) :
    (∀ t : ℝ, Form.pullback (E := E) (solution X t) w.form = w.form) ↔
      Form.IsClosed (actualOriginalLeftContraction w X.val) := by
  let Φ : ℝ × M → M := fun z => solution X z.1 z.2
  have hΦ : ActualOriginalLocalFlowOn X.val Φ univ univ := actual_complete_flow_on_univ X
  have cover : ActualOriginalLocalFlowCover X.val :=
    fun x => ⟨Φ,univ,univ,mem_univ x,hΦ⟩
  constructor
  · intro hp
    exact actual_preserving_local_flow_cover_contraction_closed w X.val fun x =>
      ⟨Φ,univ,univ,mem_univ x,hΦ,fun t _ y _ => congrFun (hp t) y⟩
  · intro hc t
    have hp := (actual_original_local_flow_preserves_iff_closed_contraction w X.val cover).mpr
      hc Φ univ univ hΦ isPreconnected_univ
    exact funext fun x => hp t (mem_univ t) x (mem_univ x)

theorem complete_symplectic_flow_iff_lie_zero (X : CompleteFields E M) :
    (∀ t : ℝ, Form.pullback (E := E) (solution X t) w.form = w.form) ↔
      ∀ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M), ActualOriginalLocalFlowOn X.val Φ T V →
        ∀ x ∈ V, actualLocalFlowLieTwoForm w Φ x = 0 := by
  have cover : ActualOriginalLocalFlowCover X.val :=
    fun x => ⟨_,univ,univ,mem_univ x,actual_complete_flow_on_univ X⟩
  exact (complete_symplectic_flow_iff_closed w X).trans
    (actual_original_local_flow_lie_zero_iff_closed_contraction w X.val cover).symm

/-- Same correspondence as in §21.3: only the subtypes change. -/
def symplectic_field_action_equiv :
    {X : CompleteFields E M // Form.IsClosed (actualOriginalLeftContraction w X.val)} ≃
    {A : RealActions E M // ∀ t : ℝ, Form.pullback (E := E) (atTime A t) w.form = w.form} :=
  (complete_field_action_equiv E M).subtypeEquiv (fun X =>
    (complete_symplectic_flow_iff_closed w X).symm)

theorem actual_symplectic_real_action_bijection :
    ∃ e : {X : CompleteFields E M // Form.IsClosed (actualOriginalLeftContraction w X.val)} ≃
      {A : RealActions E M // ∀ t : ℝ, Form.pullback (E := E) (atTime A t) w.form = w.form},
      (∀ X x, IsMIntegralCurve (I := IM) (fun t => atTime (e X).val t x) X.val.val) ∧
      (∀ A x, (e.symm A).val.val x = mfderiv IR IM (fun t => atTime A.val t x) 0 (1:ℝ)) :=
  ⟨symplectic_field_action_equiv w, fun X => solution_integral X.val, fun _ _ => rfl⟩

#print axioms actual_complete_flow_on_univ
#print axioms complete_symplectic_flow_iff_closed
#print axioms complete_symplectic_flow_iff_lie_zero
#print axioms symplectic_field_action_equiv
#print axioms actual_symplectic_real_action_bijection
end CannasHarness.Smooth.Ch21RealAction
