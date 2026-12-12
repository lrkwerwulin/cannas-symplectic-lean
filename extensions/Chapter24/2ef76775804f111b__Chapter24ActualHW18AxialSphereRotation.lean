import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The actual vertical-axis circle action on the original round sphere
of the spherical pendulum, including both poles. The horizontal
complex coordinate makes the stabilizer computation literal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Metric Function
namespace CannasHarness.Smooth.Ch24HW18

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Model := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := sphere (0 : Ambient) 1

attribute [local instance] finrank_real_complex_fact'
local instance sphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

def horizontal (x : Ambient) : ℂ := ⟨x 0, x 1⟩

theorem ambient_ext {x y : Ambient} (h : horizontal x = horizontal y) (hz : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h
  · exact hz

def ambientTurn (a : ℂ) (x : Ambient) : Ambient :=
  WithLp.toLp 2 ![(a * horizontal x).re,(a * horizontal x).im,x 2]

@[simp] theorem horizontal_turn (a : ℂ) (x : Ambient) :
    horizontal (ambientTurn a x) = a * horizontal x := by
  apply Complex.ext <;> rfl

@[simp] theorem vertical_turn (a : ℂ) (x : Ambient) : ambientTurn a x 2 = x 2 := rfl

theorem ambientTurn_mul (a b : ℂ) (x : Ambient) :
    ambientTurn (a*b) x = ambientTurn a (ambientTurn b x) := by
  apply ambient_ext
  · simp [mul_assoc]
  · rfl

theorem ambientTurn_one (x : Ambient) : ambientTurn 1 x = x := by
  apply ambient_ext
  · simp
  · rfl

theorem horizontal_norm_split (x : Ambient) :
    ‖x‖ ^ 2 = Complex.normSq (horizontal x) + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [horizontal,Complex.normSq_apply,Real.norm_eq_abs,pow_two]

def sphereTurn (g : Circle) (q : Sphere) : Sphere :=
  ⟨ambientTurn g q, by
    rw [mem_sphere_zero_iff_norm]
    have hq : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have hg : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [horizontal_norm_split,horizontal_turn,vertical_turn,Complex.normSq_mul,hg,one_mul,
      ← horizontal_norm_split,hq]⟩

@[simp] theorem sphereTurn_one (q : Sphere) : sphereTurn 1 q = q :=
  Subtype.ext (ambientTurn_one q)

theorem sphereTurn_mul (g h : Circle) (q : Sphere) :
    sphereTurn (g*h) q = sphereTurn g (sphereTurn h q) :=
  Subtype.ext (ambientTurn_mul g h q)

abbrev sphereCircleAction : MulAction Circle Sphere where
  smul := sphereTurn
  one_smul := sphereTurn_one
  mul_smul := sphereTurn_mul

private theorem ambientTurn_contDiff :
    ContDiff ℝ ∞ (fun p : ℂ × Ambient => ambientTurn p.1 p.2) := by
  have hre : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.2 i) :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (hre.mul (hx 0)).sub (him.mul (hx 1))
  · exact (hre.mul (hx 1)).add (him.mul (hx 0))
  · exact hx 2

theorem sphereTurn_joint_smooth : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞
    (fun p : Circle × Sphere => sphereTurn p.1 p.2) := by
  apply ContMDiff.codRestrict_sphere
  have hG : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun g : Circle => (g : ℂ)) := contMDiff_coe_sphere
  have hX : ContMDiff (𝓡 2) 𝓘(ℝ,Ambient) ∞ ((↑) : Sphere → Ambient) := contMDiff_coe_sphere
  have h : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,Ambient)) 𝓘(ℝ,Ambient) ∞
      (fun p : ℂ × Ambient => ambientTurn p.1 p.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact ambientTurn_contDiff.contMDiff
  exact h.comp (hG.prodMap hX)

theorem sphereTurn_smooth (g : Circle) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereTurn g) :=
  sphereTurn_joint_smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem sphereTurn_fixes_axial (q : Sphere) (hq : horizontal q = 0) (g : Circle) :
    sphereTurn g q = q := by
  apply Subtype.ext
  apply ambient_ext
  · change horizontal (ambientTurn g q) = _
    rw [horizontal_turn,hq,mul_zero]
  · rfl

theorem sphereTurn_free_off_axis (q : Sphere) (hq : horizontal q ≠ 0) (g : Circle)
    (hg : sphereTurn g q = q) : g = 1 := by
  have h := congrArg (fun t : Sphere => horizontal t) hg
  change horizontal (ambientTurn g q) = horizontal q at h
  rw [horizontal_turn] at h
  apply Subtype.ext
  change (g : ℂ) = 1
  exact mul_right_cancel₀ hq (h.trans (one_mul _).symm)

def sphereRealOrbit (q : Sphere) (t : ℝ) : Sphere :=
  sphereTurn (Circle.exp t) q

@[simp] theorem sphereRealOrbit_zero (q : Sphere) : sphereRealOrbit q 0 = q := by
  simp [sphereRealOrbit]

theorem sphereRealOrbit_joint_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡 2) ∞
    (fun p : ℝ × Sphere => sphereRealOrbit p.2 p.1) :=
  sphereTurn_joint_smooth.comp (contMDiff_circleExp.prodMap contMDiff_id)

theorem sphereRealOrbit_smooth (q : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (sphereRealOrbit q) :=
  sphereRealOrbit_joint_smooth.comp (contMDiff_id.prodMk contMDiff_const)

#print axioms sphereTurn_joint_smooth
#print axioms sphereTurn_free_off_axis
#print axioms sphereRealOrbit_joint_smooth
end CannasHarness.Smooth.Ch24HW18
