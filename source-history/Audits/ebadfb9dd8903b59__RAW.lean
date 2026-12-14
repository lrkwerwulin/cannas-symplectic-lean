import CannasHarness.Chapter22ActualPeriodicGenerator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Manifold CannasHarness.Smooth CannasHarness.Smooth.Ch21RealAction
open CannasHarness.Smooth.Ch22Periodic CannasHarness.Smooth.Ch06ActualTimeFlow
open scoped ContDiff Manifold Real CannasHarness.Smooth.Ch21RealAction
namespace RawCannasCircleAction
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM
local notation "ICP" => ModelWithCorners.prod (𝓡 1) IM
local notation "DiffM" => Diffeomorph IM IM M M ∞

theorem original_circle_factorization (ρ : Multiplicative ℝ →* DiffM)
    (hs : ContMDiff IP IM ∞ (fun z : ℝ × M => ρ (Multiplicative.ofAdd z.1) z.2)) :
    (∃! σ : Circle →* DiffM,
      ContMDiff ICP IM ∞ (fun z : Circle × M => σ z.1 z.2) ∧
      ∀ t : ℝ, ∀ x, σ (Circle.exp t) x = ρ (Multiplicative.ofAdd t) x) ↔
    (∀ x, ρ (Multiplicative.ofAdd (2*π)) x = ρ (Multiplicative.ofAdd 0) x) := by
  let A : RealActions E M := ⟨ρ,hs⟩
  constructor
  · rintro ⟨σ,⟨_,he⟩,_⟩ x
    rw [← he,← he,Circle.exp_two_pi,Circle.exp_zero]
  · intro h
    obtain ⟨B,hB,huniq⟩ := (unique_circle_action_iff A).2 (Diffeomorph.ext h)
    refine ⟨B.val,⟨B.property,fun t x => congrArg (fun f : DiffM => f x) (hB t)⟩,?_⟩
    rintro σ ⟨hσ,hc⟩
    exact congrArg Subtype.val (huniq ⟨σ,hσ⟩ fun t => Diffeomorph.ext (hc t))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "Two" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- No supplied smooth dependence on the initial point or compatible choice of curves. -/
theorem original_circle_flow (w : SymplecticForm E M) (X : (x : M) → TangentSpace IM x)
    (hs : ContMDiff IM (IM).tangent ∞ (fun x => (X x : TangentBundle IM M)))
    (hc : ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ γ (2*π) = x ∧
      ∀ t, MDifferentiableAt IR IM γ t ∧ mfderiv IR IM γ t (1:ℝ) = X (γ t)) :
    ∃! σ : Circle →* DiffM,
      ContMDiff ICP IM ∞ (fun z : Circle × M => σ z.1 z.2) ∧
      (∀ x, IsMIntegralCurve (I := IM) (fun t => σ (Circle.exp t) x) X) ∧
      ((∀ z, Form.pullback (E := E) (σ z) w.form = w.form) ↔
        Form.IsClosed (fun x => (show Two from w.form x).curryLeft (show E from X x))) := by
  have convert_curve (γ : ℝ → M)
      (hd : ∀ t, MDifferentiableAt IR IM γ t ∧ mfderiv IR IM γ t (1:ℝ) = X (γ t)) :
      IsMIntegralCurve (I := IM) γ X :=
    fun t => (timeSolution_iff_direction (fun _ => X) univ γ).mpr
      (fun r _ => hd r) t (mem_univ t)
  let F : CompleteFields E M := ⟨X,hs,fun x => by
    obtain ⟨γ,h0,_,hd⟩ := hc x
    exact ⟨γ,h0,convert_curve γ hd⟩⟩
  let Y : ReturningFields E M := ⟨F,fun x => by
    obtain ⟨γ,h0,hp,hd⟩ := hc x
    exact (solution_unique F x γ h0 (convert_curve γ hd) (2*π)).trans hp⟩
  have hint : ∀ x, IsMIntegralCurve (I := IM)
      (fun t => (fieldsToCircle E M Y).val (Circle.exp t) x) X := by
    intro x
    simp_rw [fieldsToCircle_exp]
    exact solution_integral F x
  refine ⟨(fieldsToCircle E M Y).val,
    ⟨(fieldsToCircle E M Y).property,hint,(symplectic_periodic_field_iff w Y).symm⟩,?_⟩
  rintro σ ⟨hsσ,hσ,_⟩
  have hu := (unique_circle_of_returning_field F).2 Y.property
  exact congrArg Subtype.val (hu.unique (y₁ := (⟨σ,hsσ⟩ : CircleActions E M))
    (y₂ := fieldsToCircle E M Y) hσ hint)

#print axioms original_circle_factorization
#print axioms original_circle_flow
end RawCannasCircleAction
