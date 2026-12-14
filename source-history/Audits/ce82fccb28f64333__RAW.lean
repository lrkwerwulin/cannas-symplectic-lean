import CannasHarness.Chapter21ActualSymplecticRealActionBijection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open CannasHarness.Smooth
open Set Manifold CannasHarness.Smooth.Ch21RealAction CannasHarness.Smooth.Ch06ActualTimeFlow
open scoped ContDiff Manifold CannasHarness.Smooth.Ch21RealAction
namespace RawCannasSmoothRealActions
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [T2Space M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

/-- No initial diffeomorphisms or isotopy. Pointwise existence of solutions
of the directional differential equation suffices for the unique homomorphism. -/
theorem raw_complete_vector_field_exponential (X : (x : M) → TangentSpace IM x)
    (hx : ContMDiff IM (IM).tangent ∞ (fun x => (X x : TangentBundle IM M)))
    (hc : ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ ∀ t : ℝ,
      MDifferentiableAt IR IM γ t ∧ mfderiv IR IM γ t (1:ℝ) = X (γ t)) :
    ∃! ρ : Multiplicative ℝ →* Diffeomorph IM IM M M ∞,
      ContMDiff IP IM ∞ (fun z : ℝ × M => ρ (Multiplicative.ofAdd z.1) z.2) ∧
      (∀ x, ρ (Multiplicative.ofAdd 0) x = x) ∧
      (∀ t s : ℝ, ∀ x, ρ (Multiplicative.ofAdd (t+s)) x =
        ρ (Multiplicative.ofAdd t) (ρ (Multiplicative.ofAdd s) x)) ∧
      (∀ t : ℝ, (ρ (Multiplicative.ofAdd t)).symm = ρ (Multiplicative.ofAdd (-t))) ∧
      ∀ x, ∀ t : ℝ,
        MDifferentiableAt IR IM (fun s => ρ (Multiplicative.ofAdd s) x) t ∧
        mfderiv IR IM (fun s => ρ (Multiplicative.ofAdd s) x) t (1:ℝ) =
          X (ρ (Multiplicative.ofAdd t) x) := by
  have aux (γ : ℝ → M) (hd : ∀ t, MDifferentiableAt IR IM γ t ∧
      mfderiv IR IM γ t (1:ℝ) = X (γ t)) : IsMIntegralCurve (I := IM) γ X :=
    fun t => (timeSolution_iff_direction (fun _ => X) univ γ).mpr
      (fun r _ => hd r) t (mem_univ t)
  let V : CompleteFields E M := ⟨X,hx,fun x => by
    obtain ⟨γ,hγ,hg⟩ := hc x
    exact ⟨γ,hγ,aux γ hg⟩⟩
  refine ⟨solution_hom V, ⟨solution_smooth V, solution_zero V, solution_add V,
    flow_signed_inverse V, solution_velocity V⟩, ?_⟩
  rintro ψ ⟨_,h0,_,_,hψ⟩
  apply MonoidHom.ext
  intro t
  apply Diffeomorph.ext
  intro x
  exact (solution_unique V x (fun s => ψ (Multiplicative.ofAdd s) x)
    (h0 x) (aux _ (hψ x)) t.toAdd).symm

/-- The original two-sided correspondence, with no project data structures
in the two types and with the inverse fixed to be differentiation at zero. -/
theorem raw_smooth_real_action_correspondence :
    ∃ e :
      {X : (x : M) → TangentSpace IM x //
        ContMDiff IM (IM).tangent ∞ (fun x => (X x : TangentBundle IM M)) ∧
        ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve (I := IM) γ X} ≃
      {ρ : Multiplicative ℝ →* Diffeomorph IM IM M M ∞ //
        ContMDiff IP IM ∞ (fun z : ℝ × M => ρ (Multiplicative.ofAdd z.1) z.2)},
      (∀ X x, IsMIntegralCurve (I := IM)
        (fun t => (e X).val (Multiplicative.ofAdd t) x) X.val) ∧
      (∀ A x, (e.symm A).val x =
        mfderiv IR IM (fun t => A.val (Multiplicative.ofAdd t) x) 0 (1:ℝ)) :=
  actual_complete_field_action_bijection

#print axioms raw_complete_vector_field_exponential
#print axioms raw_smooth_real_action_correspondence
end RawCannasSmoothRealActions

namespace RawCannasSymplecticActions
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [T2Space M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM
local notation "Two" => (E [⋀^Fin 2]→L[ℝ]ℝ)

theorem raw_symplectic_field_action_equivalence (w : SymplecticForm E M) :
    ∃ e :
      {X : {V : (x : M) → TangentSpace IM x //
        ContMDiff IM (IM).tangent ∞ (fun x => (V x : TangentBundle IM M)) ∧
        ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve (I := IM) γ V} //
        Form.IsClosed (fun x => (show Two from w.form x).curryLeft (show E from X.val x))} ≃
      {A : {ρ : Multiplicative ℝ →* Diffeomorph IM IM M M ∞ //
        ContMDiff IP IM ∞ (fun z : ℝ × M => ρ (Multiplicative.ofAdd z.1) z.2)} //
        ∀ t : ℝ, Form.pullback (E := E) (A.val (Multiplicative.ofAdd t)) w.form = w.form},
      (∀ X x, IsMIntegralCurve (I := IM)
        (fun t => (e X).val.val (Multiplicative.ofAdd t) x) X.val.val) ∧
      (∀ A x, (e.symm A).val.val x =
        mfderiv IR IM (fun t => A.val.val (Multiplicative.ofAdd t) x) 0 (1:ℝ)) :=
  actual_symplectic_real_action_bijection w

#print axioms raw_symplectic_field_action_equivalence
end RawCannasSymplecticActions
