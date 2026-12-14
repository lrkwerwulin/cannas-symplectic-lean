import CannasHarness.Chapter06ActualMaximalTimeFlow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-! Cannas da Silva §§21.1 and 21.3. From a smooth vector field with
pointwise complete integral curves to a smooth action of the reals.
There is no supplied isotopy, joint flow, uniqueness or action law. -/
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

/-- Composition in the original order: (f * g)(x) = f(g(x)). -/
scoped instance realDiffGroup : Group (Diffeomorph IM IM M M ∞) where
  one := Diffeomorph.refl IM M ∞
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := Diffeomorph.ext fun _ => rfl
  mul_one _ := Diffeomorph.ext fun _ => rfl
  one_mul _ := Diffeomorph.ext fun _ => rfl
  inv_mul_cancel f := Diffeomorph.ext fun x => f.symm_apply_apply x

variable (E M) in
/-- All smooth actions, expressed as homomorphisms into Diff(M) with
smooth joint evaluation. The source is (ℝ,+), in multiplicative notation. -/
abbrev RealActions :=
  {ρ : Multiplicative ℝ →* Diffeomorph IM IM M M ∞ //
    ContMDiff IP IM ∞ (fun q : ℝ × M => ρ (Multiplicative.ofAdd q.1) q.2)}

variable [IsManifold 𝓘(ℝ,E) ∞ M]
variable (E M) in
/-- The genuine global IVP condition, with no regularity in the initial
point imposed on the family of witnesses. -/
abbrev CompleteFields :=
  {X : (x : M) → TangentSpace IM x //
    ContMDiff IM (IM).tangent ∞ (fun x => (X x : TangentBundle IM M)) ∧
      ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve (I := IM) γ X}

variable (X : CompleteFields E M)

abbrev stationary : ActualTimeField E M := fun _ => X.val

theorem stationary_smooth : SmoothTimeField (stationary X) :=
  X.property.1.comp contMDiff_fst

abbrev solution (t : ℝ) (x : M) := actualMaximalTimeEval (stationary X) 0 x t

variable [T2Space M]

theorem all_real_times (x : M) (t : ℝ) : t ∈ actualMaximalTimeDomain (stationary X) 0 x := by
  obtain ⟨γ,h0,hγ⟩ := X.property.2 x
  have h := actualMaximalTimeEval_extends (stationary_smooth X) isOpen_univ
    ordConnected_univ (mem_univ (0:ℝ)) γ (fun s _ => hγ s) h0
  exact h.1 (mem_univ t)

theorem solution_integral (x : M) :
    IsMIntegralCurve (I := IM) (fun t => solution X t x) X.val :=
  fun t => actualMaximalTimeEval_solves (stationary_smooth X) 0 x t (all_real_times X x t)

theorem solution_velocity (x : M) (t : ℝ) :
    MDifferentiableAt IR IM (fun s => solution X s x) t ∧
    mfderiv IR IM (fun s => solution X s x) t (1:ℝ) = X.val (solution X t x) :=
  (timeSolution_iff_direction (stationary X) univ (fun s => solution X s x)).mp
    (fun u _ => solution_integral X x u) t (mem_univ t)

theorem solution_unique (x : M) (γ : ℝ → M) (h0 : γ 0 = x)
    (hγ : IsMIntegralCurve (I := IM) γ X.val) (t : ℝ) : solution X t x = γ t :=
  (actualMaximalTimeEval_extends (stationary_smooth X) isOpen_univ ordConnected_univ
    (mem_univ (0:ℝ)) γ (fun s _ => hγ s) h0).2 (mem_univ t)

theorem solution_add (t s : ℝ) (x : M) :
    solution X (t+s) x = solution X t (solution X s x) :=
  (solution_unique X _ _ (by simp) ((solution_integral X x).comp_add s) t).symm

variable [FiniteDimensional ℝ E]

theorem solution_zero (x : M) : solution X 0 x = x :=
  (actualMaximalTimeDomain_initial (stationary_smooth X) 0 x).2

theorem solution_smooth :
    ContMDiff IP IM ∞ (fun z : ℝ × M => solution X z.1 z.2) := by
  have h := (actualMaximalTimeFlow_open_and_jointly_smooth (stationary_smooth X)).2
  have hi : ContMDiff IP (ModelWithCorners.prod IR IP) ∞
      (fun z : ℝ × M => (z.1, (0:ℝ), z.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  exact contMDiffOn_univ.mp (h.comp hi.contMDiffOn (fun z _ => all_real_times X z.2 z.1))

def solution_diffeomorph (t : ℝ) : Diffeomorph IM IM M M ∞ where
  toFun := solution X t
  invFun := solution X (-t)
  left_inv x := by rw [← solution_add, neg_add_cancel, solution_zero]
  right_inv x := by rw [← solution_add, add_neg_cancel, solution_zero]
  contMDiff_toFun := (solution_smooth X).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (solution_smooth X).comp (contMDiff_const.prodMk contMDiff_id)

/-- Corollary 21.1, as an actual group homomorphism for a complete field. -/
def solution_hom : Multiplicative ℝ →* Diffeomorph IM IM M M ∞ where
  toFun t := solution_diffeomorph X t.toAdd
  map_one' := Diffeomorph.ext (solution_zero X)
  map_mul' t s := Diffeomorph.ext (solution_add X t.toAdd s.toAdd)

def flow_action : RealActions E M := ⟨solution_hom X, solution_smooth X⟩

/-- The inverse is at opposite signed time, not just an abstract inverse. -/
theorem flow_signed_inverse (t : ℝ) :
    ((solution_hom X) (Multiplicative.ofAdd t)).symm =
    (solution_hom X) (Multiplicative.ofAdd (-t)) :=
  Diffeomorph.ext fun _ => rfl

theorem actual_complete_field_action :
    ∃ ρ : Multiplicative ℝ →* Diffeomorph IM IM M M ∞,
      ContMDiff IP IM ∞ (fun q : ℝ × M => ρ (Multiplicative.ofAdd q.1) q.2) ∧
      (∀ x : M, IsMIntegralCurve (I := IM) (fun t => ρ (Multiplicative.ofAdd t) x) X.val) ∧
      (∀ t : ℝ, (ρ (Multiplicative.ofAdd t)).symm = ρ (Multiplicative.ofAdd (-t))) :=
  ⟨solution_hom X, solution_smooth X, solution_integral X, flow_signed_inverse X⟩

#print axioms all_real_times
#print axioms solution_integral
#print axioms solution_velocity
#print axioms solution_unique
#print axioms solution_add
#print axioms solution_smooth
#print axioms solution_diffeomorph
#print axioms solution_hom
#print axioms actual_complete_field_action
end CannasHarness.Smooth.Ch21RealAction
