import CannasHarness.Chapter24ActualHW18CotangentPoleFibres
import CannasHarness.Chapter24ActualHW18SmoothCotangentAction

/-! Original Homework 18 (5), on the actual round cotangent bundle.
Every nonzero value is regular and its literal level carries a free
circle action; the two pole fibres have J = 0 and exact stabilizers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function Metric
namespace CannasHarness.Smooth.Ch24HW18

local instance originalLevelSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)

def equatorialPoint : Sphere :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem literal_equatorial_orbit_sine :
    (fun t : ℝ => (sphereRealOrbit equatorialPoint t).val 1) = Real.sin := by
  funext t
  have hq : horizontal equatorialPoint = 1 := by
    apply Complex.ext <;> simp [horizontal,equatorialPoint]
  change (((Circle.exp t : ℂ) * horizontal equatorialPoint).im) = Real.sin t
  rw [hq,mul_one]
  exact Complex.exp_ofReal_mul_I_im t

/-- J takes every real value: at the positive x-axis point, the differential
of the second Cartesian coordinate pairs to 1 with the literal generator. -/
theorem nativeAngularMomentum_surjective : Function.Surjective nativeAngularMomentum := by
  let q := equatorialPoint
  let Y : Sphere → ℝ := fun x => x.val 1
  let α : Model →L[ℝ] ℝ := mfderiv I JR Y q
  have hCp : ContDiff ℝ ∞ (fun x : Ambient => x 1) :=
    contDiff_piLp_apply (p := 2)
  have hInc : ContMDiff I 𝓘(ℝ,Ambient) ∞ (Subtype.val : Sphere → Ambient) :=
    contMDiff_coe_sphere
  have hY : ContMDiff I JR ∞ Y := hCp.contMDiff.comp hInc
  have he : Y ∘ sphereRealOrbit q = Real.sin := literal_equatorial_orbit_sine
  have h : fderiv ℝ Real.sin (0 : ℝ) = α.comp (mfderiv JR I (sphereRealOrbit q) 0) := by
    have hYd : MDifferentiableAt I JR Y q :=
      (hY.contMDiffAt (x := q)).mdifferentiableAt (by simp)
    have hOd : MDifferentiableAt JR I (sphereRealOrbit q) (0 : ℝ) :=
      ((sphereRealOrbit_smooth q).contMDiffAt (x := (0 : ℝ))).mdifferentiableAt (by simp)
    have hh := mfderiv_comp_of_eq (x := (0 : ℝ)) (y := q) hYd hOd (sphereRealOrbit_zero q)
    rw [he,mfderiv_eq_fderiv,sphereRealOrbit_zero] at hh
    exact hh
  have hEval := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  rw [(Real.hasDerivAt_sin 0).hasFDerivAt.fderiv] at hEval
  change (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos 0)) (1 : ℝ) =
    α (nativeAxialVelocity q) at hEval
  rw [Real.cos_zero,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hEval
  have h1 : α (nativeAxialVelocity q) = (1 : ℝ) := hEval.symm
  intro j
  refine ⟨Bundle.TotalSpace.mk' DualModel q (j • α),?_⟩
  change j * α (nativeAxialVelocity q) = j
  rw [h1,mul_one]

theorem actualNorthSouthCotangentFibres (p : Phase)
    (hp : p.proj = northPole ∨ p.proj = southPole) :
    nativeAngularMomentum p = 0 ∧
    ∀ g : Circle, cotangentTurn g p = p ↔ g = 1 ∨ (show DualModel from p.snd) = 0 := by
  have hz := (axial_is_north_or_south p.proj).mpr hp
  refine ⟨nativeAngularMomentum_eq_zero_on_axis p hz,?_⟩
  intro g
  by_cases hg : g = 1
  · subst g
    simp
  · simpa only [hg,false_or] using cotangentTurn_fixed_iff_pole_covector_zero p hz g hg

theorem homework18_5_actual_nonzero_regular_free_and_pole_fibres :
    (∀ j : ℝ, j ≠ 0 →
      Nonempty (MomentumLevel j) ∧
      (∀ p : MomentumLevel j, Function.Surjective
        (show Model × DualModel →L[ℝ] ℝ from mfderiv PhaseI JR nativeAngularMomentum p.val)) ∧
      (∀ (p : MomentumLevel j) (g : Circle),
        (actualMomentumLevelCircleAction j).smul g p = p → g = 1)) ∧
    ∀ p : Phase, p.proj = northPole ∨ p.proj = southPole →
      nativeAngularMomentum p = 0 ∧
      ∀ g : Circle, cotangentTurn g p = p ↔ g = 1 ∨ (show DualModel from p.snd) = 0 := by
  refine ⟨?_,actualNorthSouthCotangentFibres⟩
  intro j hj
  obtain ⟨p,hp⟩ := nativeAngularMomentum_surjective j
  refine ⟨⟨⟨p,hp⟩⟩,?_,nativeMomentumLevel_free j hj⟩
  intro v
  exact nativeAngularMomentum_derivative_surjective_of_ne_zero v.val
    (fun h => hj (v.property.symm.trans h))

#print axioms nativeAngularMomentum_surjective
#print axioms actualNorthSouthCotangentFibres
#print axioms homework18_5_actual_nonzero_regular_free_and_pole_fibres
end CannasHarness.Smooth.Ch24HW18
