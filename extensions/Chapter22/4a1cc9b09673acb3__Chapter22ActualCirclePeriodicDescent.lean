import CannasHarness.Chapter21ActualSymplecticRealActionBijection
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Cannas §22.1, p.133. A real action fixed at time 2π descends uniquely
to a jointly smooth action of the actual Mathlib Circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Function Manifold
open scoped ContDiff Manifold Real
namespace CannasHarness.Smooth.Ch22Periodic
open Ch21RealAction
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓡 1
local notation "ICP" => ModelWithCorners.prod IC IM
local notation "DiffM" => Diffeomorph IM IM M M ∞

variable (E M) in
abbrev CircleActions :=
  {σ : Circle →* DiffM // ContMDiff ICP IM ∞ (fun q : Circle × M => σ q.1 q.2)}

variable (E M) in
abbrev PeriodicActions :=
  {A : RealActions E M // atTime A (2*π) = atTime A 0}

def via_exp (B : CircleActions E M) : RealActions E M where
  val := {
    toFun := fun t => B.val (Circle.exp t.toAdd)
    map_one' := by change B.val (Circle.exp 0) = 1; rw [Circle.exp_zero,map_one]
    map_mul' := by
      intro s t
      change B.val (Circle.exp (s.toAdd+t.toAdd)) = _
      rw [Circle.exp_add,map_mul] }
  property := B.property.comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

theorem via_exp_apply (B : CircleActions E M) (t : ℝ) :
    atTime (via_exp B) t = B.val (Circle.exp t) := rfl

def liftCircle (B : CircleActions E M) : PeriodicActions E M :=
  ⟨via_exp B,by rw [via_exp_apply,via_exp_apply,Circle.exp_two_pi,Circle.exp_zero]⟩

variable (A : PeriodicActions E M)

theorem actual_period : Function.Periodic (atTime A.val) (2*π) := by
  intro t
  apply Diffeomorph.ext
  intro x
  rw [atTime_add,A.property,atTime_zero]

theorem same_angle {s t : ℝ} (h : Circle.exp s = Circle.exp t) :
    atTime A.val s = atTime A.val t := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  rw [hm,← zsmul_eq_mul]
  exact (actual_period A).zsmul m t

/-- The rotated argument is smooth at the chosen center, including at -1. -/
def centeredAngle (z w : Circle) : ℝ := Complex.arg z + Complex.arg (z⁻¹ * w : Circle)

theorem centeredAngle_exp (z w : Circle) : Circle.exp (centeredAngle z w) = w := by
  rw [centeredAngle,Circle.exp_add,Circle.exp_arg,Circle.exp_arg,mul_inv_cancel_left]

theorem centeredAngle_smooth (z : Circle) : ContMDiffAt IC IR ∞ (centeredAngle z) z := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff IC 𝓘(ℝ,ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
  have hr : ContMDiff IC IC ∞ (fun w : Circle => z⁻¹ * w) :=
    contMDiff_const.mul contMDiff_id
  have h1 : ((z⁻¹ * z : Circle) : ℂ) ∈ Complex.slitPlane := by simp
  have hl : ContDiffAt ℝ ∞ Complex.log ((z⁻¹ * z : Circle) : ℂ) :=
    (Complex.contDiffAt_log (n := ∞) h1).restrict_scalars ℝ
  have h := (Complex.imCLM.contDiff.contDiffAt.comp _ hl).contMDiffAt.comp z
    (hc.comp hr).contMDiffAt
  have hd : ContMDiffAt IC IR ∞ (fun w : Circle => Complex.arg (z⁻¹ * w : Circle)) z := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using h
  exact contMDiffAt_const.add hd

def atPhase (z : Circle) : DiffM := atTime A.val (Complex.arg z)

theorem atPhase_exp (t : ℝ) : atPhase A (Circle.exp t) = atTime A.val t :=
  same_angle A (Circle.exp_arg _)

theorem atPhase_smooth :
    ContMDiff ICP IM ∞ (fun q : Circle × M => atPhase A q.1 q.2) := by
  intro p
  have he : (fun q : Circle × M => atPhase A q.1 q.2) =
      (fun q : Circle × M => atTime A.val (centeredAngle p.1 q.1) q.2) := by
    funext q
    rw [← atPhase_exp,centeredAngle_exp]
  rw [he]
  exact A.val.property.contMDiffAt.comp p
    (((centeredAngle_smooth p.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd)

def descend : CircleActions E M where
  val := {
    toFun := atPhase A
    map_one' := by
      rw [← Circle.exp_zero,atPhase_exp]
      exact A.val.val.map_one
    map_mul' := by
      intro z w
      obtain ⟨s,rfl⟩ := Circle.exp_surjective z
      obtain ⟨t,rfl⟩ := Circle.exp_surjective w
      rw [← Circle.exp_add,atPhase_exp,atPhase_exp,atPhase_exp]
      exact A.val.val.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) }
  property := atPhase_smooth A

theorem descend_exp (t : ℝ) : (descend A).val (Circle.exp t) = atTime A.val t :=
  atPhase_exp A t

variable (E M) in
def circleEquiv : CircleActions E M ≃ PeriodicActions E M where
  toFun := liftCircle
  invFun := descend
  left_inv B := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    exact descend_exp (liftCircle B) t
  right_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro t
    exact descend_exp B t.toAdd

theorem unique_circle_action_iff (B : RealActions E M) :
    (∃! C : CircleActions E M, ∀ t : ℝ, C.val (Circle.exp t) = atTime B t) ↔
      atTime B (2*π) = atTime B 0 := by
  constructor
  · rintro ⟨C,hC,_⟩
    rw [← hC,← hC,Circle.exp_two_pi,Circle.exp_zero]
  · intro h
    let P : PeriodicActions E M := ⟨B,h⟩
    refine ⟨descend P,descend_exp P,?_⟩
    intro C hC
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    exact (hC t).trans (descend_exp P t).symm

#print axioms actual_period
#print axioms same_angle
#print axioms centeredAngle_exp
#print axioms centeredAngle_smooth
#print axioms atPhase_smooth
#print axioms descend_exp
#print axioms circleEquiv
#print axioms unique_circle_action_iff
end CannasHarness.Smooth.Ch22Periodic
