import CannasHarness.Chapter21ActualCompleteFieldAction
import CannasHarness.Chapter06ActualNativeIsotopyGenerator

/-! Cannas da Silva §21.3, printed p.129: the converse and actual
one-to-one correspondence. Differentiate the original action at zero;
the time-shift identity transports the derivative to every real time. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch21RealAction
open Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

variable (A : RealActions E M)

abbrev atTime (t : ℝ) : Diffeomorph IM IM M M ∞ := A.val (Multiplicative.ofAdd t)

theorem atTime_zero (x : M) : atTime A 0 x = x := by
  change A.val 1 x = x
  rw [map_one]
  rfl

theorem atTime_add (s t : ℝ) (x : M) : atTime A (s+t) x = atTime A s (atTime A t x) := by
  change A.val (Multiplicative.ofAdd s * Multiplicative.ofAdd t) x = _
  rw [map_mul]
  rfl

def underlying_isotopy : Isotopy E M where
  atTime := atTime A
  starts := atTime_zero A
  smooth := A.property.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- Literal time-zero derivative at each original point. -/
def infinitesimal (x : M) : TangentSpace IM x :=
  mfderiv IR IM (fun t => atTime A t x) 0 (1:ℝ)

theorem infinitesimal_ode (x : M) (t : ℝ) :
    MDifferentiableAt IR IM (fun r => atTime A r x) t ∧
    mfderiv IR IM (fun r => atTime A r x) t (1:ℝ) = infinitesimal A (atTime A t x) := by
  let c : ℝ → M := fun r => atTime A r x
  have hc : ContMDiff IR IM ∞ c := A.property.comp (contMDiff_id.prodMk contMDiff_const)
  have hD (u : ℝ) : MDifferentiableAt IR IM c u := hc.mdifferentiableAt (by simp)
  refine ⟨hD t, ?_⟩
  have he : (fun r => atTime A r (atTime A t x)) = c ∘ (· + t) :=
    funext fun r => (atTime_add A r t x).symm
  have ht : HasMFDerivAt IR IR (· + t) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).add_const t).hasMFDerivAt
  have hp := ((hD (0 + t)).hasMFDerivAt.comp (0 : ℝ) ht).mfderiv
  let F (s : ℝ) : E := mfderiv IR IM c s (1:ℝ)
  let D (f : ℝ → M) : E := mfderiv IR IM f 0 (1:ℝ)
  change F t = D (fun r => atTime A r (atTime A t x))
  rw [he]
  exact (congrArg F (zero_add t).symm).trans
    (congrArg (fun f : ℝ →L[ℝ] E => f (1 : ℝ)) hp).symm

theorem orbit_integral (x : M) :
    IsMIntegralCurve (I := IM) (fun t => atTime A t x) (infinitesimal A) := by
  have h := (timeSolution_iff_direction (fun _ => infinitesimal A) univ
    (fun t => atTime A t x)).mpr (fun t _ => infinitesimal_ode A x t)
  exact fun t => h t (mem_univ t)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

theorem infinitesimal_smooth :
    ContMDiff IM (IM).tangent ∞ (fun x : M => (infinitesimal A x : TangentBundle IM M)) := by
  let ρ := underlying_isotopy A
  have he : infinitesimal A = actualNativeIsotopyGenerator ρ 0 := by
    funext x
    have h0 : (ρ.atTime 0).symm x = x := by
      exact (ρ.starts _).symm.trans ((ρ.atTime 0).apply_symm_apply x)
    unfold actualNativeIsotopyGenerator
    rw [h0]
    rfl
  rw [he]
  have hi : ContMDiff IM (ModelWithCorners.prod IM IR) ∞
      (fun x : M => (x,(0:ℝ))) := contMDiff_id.prodMk contMDiff_const
  exact (actualNativeIsotopyGenerator_smooth ρ).comp hi

def generator : CompleteFields E M :=
  ⟨infinitesimal A, infinitesimal_smooth A, fun x =>
    ⟨fun t => atTime A t x, atTime_zero A x, orbit_integral A x⟩⟩

variable [T2Space M]

theorem generator_of_flow (X : CompleteFields E M) : generator (flow_action X) = X := by
  apply Subtype.ext
  funext x
  let F : M → E := X.val
  exact (solution_velocity X x 0).2.trans (congrArg F (solution_zero X x))

theorem flow_of_generator : flow_action (generator A) = A := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro t
  apply Diffeomorph.ext
  intro x
  exact solution_unique (generator A) x (fun s => atTime A s x)
    (atTime_zero A x) (orbit_integral A x) t.toAdd

variable (E M) in
/-- The two-sided book correspondence without a compactness hypothesis. -/
def complete_field_action_equiv : CompleteFields E M ≃ RealActions E M where
  toFun X := flow_action X
  invFun B := generator B
  left_inv X := generator_of_flow X
  right_inv B := flow_of_generator B

theorem actual_complete_field_action_bijection :
    ∃ e : CompleteFields E M ≃ RealActions E M,
      (∀ X x, IsMIntegralCurve (I := IM) (fun t => atTime (e X) t x) X.val) ∧
      (∀ B x, (e.symm B).val x = mfderiv IR IM (fun t => atTime B t x) 0 (1:ℝ)) :=
  ⟨complete_field_action_equiv E M, fun X => solution_integral X, fun _ _ => rfl⟩

#print axioms infinitesimal_ode
#print axioms orbit_integral
#print axioms infinitesimal_smooth
#print axioms generator_of_flow
#print axioms flow_of_generator
#print axioms actual_complete_field_action_bijection
end CannasHarness.Smooth.Ch21RealAction
