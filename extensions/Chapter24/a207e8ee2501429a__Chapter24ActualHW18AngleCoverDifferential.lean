import CannasHarness.Chapter24ActualHW18AngularTautological

/-! The real angular parametrization has surjective differential in the
actual circle factor, with the other two coordinates unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance angleCoverFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
abbrev PendulumReducedCoordinates := AxialHeightDomain × ℝ
abbrev PendulumLevelCoordinates := Circle × PendulumReducedCoordinates
abbrev PendulumLevelModel := EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓡 1
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))

def circleClock (g : Circle) (t : ℝ) : Circle := Circle.exp t * g

theorem circleClock_start (g : Circle) : circleClock g 0 = g := by
  simp [circleClock]

theorem circleClock_smooth (g : Circle) : ContMDiff JR IC ∞ (circleClock g) := by
  exact (contMDiff_circleExp : ContMDiff JR IC ∞ Circle.exp).mul contMDiff_const

def circleClockSine (g h : Circle) : ℝ := ((h * g⁻¹ : Circle) : ℂ).im

theorem circleClockSine_smooth (g : Circle) : ContMDiff IC JR ∞ (circleClockSine g) := by
  have hm : ContMDiff IC IC ∞ (fun h : Circle => h*g⁻¹) := contMDiff_id.mul contMDiff_const
  have hi : ContMDiff IC 𝓘(ℝ,ℂ) ∞ (fun h : Circle => (h : ℂ)) := by
    change ContMDiff IC 𝓘(ℝ,ℂ) ∞ (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ)
    exact contMDiff_coe_sphere
  have hf : ContMDiff 𝓘(ℝ,ℂ) JR ∞ Complex.im := Complex.imCLM.contDiff.contMDiff
  exact (hf.comp hi).comp hm

theorem circleClock_sine_composition (g : Circle) : circleClockSine g ∘ circleClock g = Real.sin := by
  funext t
  have h : circleClock g t * g⁻¹ = Circle.exp t := by
    simp [circleClock,mul_assoc]
  change (((circleClock g t * g⁻¹ : Circle) : ℂ).im) = Real.sin t
  rw [h]
  exact Complex.exp_ofReal_mul_I_im t

theorem circleClock_mfderiv_surjective (g : Circle) :
    Surjective (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv JR IC (circleClock g) (0 : ℝ)) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv JR IC (circleClock g) (0 : ℝ)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv IC JR (circleClockSine g) (circleClock g 0)
  have h1 : MDifferentiableAt JR IC (circleClock g) (0 : ℝ) :=
    (circleClock_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt IC JR (circleClockSine g) (circleClock g 0) :=
    (circleClockSine_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hh := mfderiv_comp (0 : ℝ) h2 h1
  rw [circleClock_sine_composition,mfderiv_eq_fderiv,(Real.hasDerivAt_sin 0).hasFDerivAt.fderiv] at hh
  have hv := congrArg (fun F : ℝ →L[ℝ] ℝ => F (1 : ℝ)) hh
  change (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos 0)) (1 : ℝ) = L (D 1) at hv
  rw [Real.cos_zero,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hv
  have hu : (D 1) 0 ≠ 0 := by
    intro h
    have he : D 1 = 0 := by
      ext i
      fin_cases i
      exact h
    rw [he,map_zero] at hv
    exact one_ne_zero hv
  intro v
  let t := v 0 / (D 1) 0
  refine ⟨t,?_⟩
  change D t = v
  have hD : D t = t • D 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [hD]
  ext i
  fin_cases i
  change (v 0 / (D 1) 0) * (D 1) 0 = v 0
  exact div_mul_cancel₀ _ hu

def angularLevelCover (g : Circle) (p : PendulumAngularCoordinates) : PendulumLevelCoordinates :=
  (circleClock g p.1,p.2)

theorem angularLevelCover_smooth (g : Circle) :
    ContMDiff JT JC ∞ (angularLevelCover g) := by
  have hI : ContMDiff JP JP ∞ (id : PendulumReducedCoordinates → PendulumReducedCoordinates) := contMDiff_id
  exact (circleClock_smooth g).prodMap hI

theorem angularLevelCover_start (q : PendulumLevelCoordinates) :
    angularLevelCover q.1 (0,q.2) = q := Prod.ext (circleClock_start q.1) rfl

theorem angularLevelCover_mfderiv_at_start (q : PendulumLevelCoordinates) :
    mfderiv JT JC (angularLevelCover q.1) (0,q.2) =
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv JR IC (circleClock q.1) (0 : ℝ)).prodMap
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  have hClock : MDifferentiableAt JR IC (circleClock q.1) (0 : ℝ) :=
    (circleClock_smooth q.1).contMDiffAt.mdifferentiableAt (by simp)
  have hI : MDifferentiableAt JP JP (id : PendulumReducedCoordinates → PendulumReducedCoordinates) q.2 :=
    mdifferentiableAt_id
  have hd := mfderiv_prodMap (p := ((0 : ℝ),q.2)) hClock hI
  rw [mfderiv_id] at hd
  exact hd

theorem angularLevelCover_mfderiv_surjective (q : PendulumLevelCoordinates) :
    Surjective (show (ℝ × (ℝ × ℝ)) →L[ℝ] PendulumLevelModel from
      mfderiv JT JC (angularLevelCover q.1) (0,q.2)) := by
  intro v
  obtain ⟨a,ha⟩ := circleClock_mfderiv_surjective q.1 v.1
  refine ⟨(a,v.2),?_⟩
  rw [angularLevelCover_mfderiv_at_start]
  exact Prod.ext ha rfl

theorem angularLevelCover_mfderiv_snd (q : PendulumLevelCoordinates) (v : ℝ × (ℝ × ℝ)) :
    (show PendulumLevelModel from mfderiv JT JC (angularLevelCover q.1) (0,q.2) v).2 = v.2 := by
  rw [angularLevelCover_mfderiv_at_start]
  rfl

#print axioms circleClock_mfderiv_surjective
#print axioms angularLevelCover_mfderiv_surjective
#print axioms angularLevelCover_mfderiv_snd
end CannasHarness.Smooth.Ch24HW18
