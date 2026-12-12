import CannasHarness.Chapter11StandardSphereComplete
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # The actual native radial diffeomorphism with logarithmic squared radius
Cannas print64/PDF72:b003–b004: (p,tau) maps to exp(tau/2)p, inverse
(v/||v||,2log||v||). The target is the genuine open punctured ambient manifold.
No inverse map, smoothness, or product identification is supplied as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SphereRadialDiffeomorph
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2*n+1))
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩

def punctured (n : ℕ) : Opens (ReebSphereAmbient n) := ⟨{v | v ≠ 0},isOpen_compl_singleton⟩

def radialOut (n : ℕ) (pt : ReebUnitSphere n × ℝ) : punctured n :=
  ⟨Real.exp (pt.2/2) • pt.1.val,smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere pt.1)⟩

theorem normalize_mem (n : ℕ) (v : punctured n) : ‖v.val‖⁻¹ • v.val ∈ sphere (0 : ReebSphereAmbient n) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]

def normalize (n : ℕ) (v : punctured n) : ReebUnitSphere n := ⟨‖v.val‖⁻¹ • v.val,normalize_mem n v⟩
def radialIn (n : ℕ) (v : punctured n) : ReebUnitSphere n × ℝ := (normalize n v,2*Real.log ‖v.val‖)

theorem radialOut_norm (n : ℕ) (pt : ReebUnitSphere n × ℝ) :
    ‖(radialOut n pt).val‖ = Real.exp (pt.2/2) := by
  simp only [radialOut,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mem_sphere_zero_iff_norm.mp pt.1.property,mul_one]

theorem radialIn_radialOut (n : ℕ) (pt : ReebUnitSphere n × ℝ) : radialIn n (radialOut n pt) = pt := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖(radialOut n pt).val‖⁻¹ • (Real.exp (pt.2/2) • pt.1.val) = pt.1.val
    rw [radialOut_norm,smul_smul,inv_mul_cancel₀ (Real.exp_ne_zero _),one_smul]
  · change 2*Real.log ‖(radialOut n pt).val‖ = pt.2
    rw [radialOut_norm,Real.log_exp]
    ring

theorem radialOut_radialIn (n : ℕ) (v : punctured n) : radialOut n (radialIn n v) = v := by
  apply Subtype.ext
  change Real.exp ((2*Real.log ‖v.val‖)/2) • (‖v.val‖⁻¹ • v.val) = v.val
  rw [show (2*Real.log ‖v.val‖)/2=Real.log ‖v.val‖ by ring,
    Real.exp_log (norm_pos_iff.mpr v.property),smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr v.property),one_smul]

/-- Actual norm smoothness on the open punctured manifold. -/
theorem punctured_norm_smooth (n : ℕ) :
    ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ℝ) ∞ (fun v : punctured n => ‖v.val‖) := by
  intro v
  apply contMDiffAt_subtype_iff.mpr
  exact (contDiffAt_norm ℝ v.property).contMDiffAt

/-- Actual outward map smoothness into the genuine open target. -/
theorem radialOut_smooth (n : ℕ) :
    ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞ (radialOut n) := by
  apply (ContMDiff.subtypeVal_comp_iff (punctured n) (radialOut n)).mp
  have ht : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun pt : ReebUnitSphere n × ℝ => pt.2/2) :=
    by
      have h : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
          (fun pt : ReebUnitSphere n × ℝ => (1/2 : ℝ)*pt.2) :=
        ((1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp contMDiff_snd
      convert h using 1
      funext pt
      ring
  have he : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun pt : ReebUnitSphere n × ℝ => Real.exp (pt.2/2)) := Real.contDiff_exp.contMDiff.comp ht
  have hp : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun pt : ReebUnitSphere n × ℝ => pt.1.val) := contMDiff_coe_sphere.comp contMDiff_fst
  exact he.smul hp

theorem normalize_smooth (n : ℕ) :
    ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,Model n) ∞ (normalize n) := by
  have hi : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun v : punctured n => v.val) := contMDiff_subtype_val
  have hr := (punctured_norm_smooth n).inv₀ (fun v => norm_ne_zero_iff.mpr v.property)
  have hAmbient : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun v : punctured n => ‖v.val‖⁻¹ • v.val) := hr.smul hi
  exact hAmbient.codRestrict_sphere (n := 2*n+1) (normalize_mem n)

theorem radialIn_smooth (n : ℕ) :
    ContMDiff 𝓘(ℝ,ReebSphereAmbient n) ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) ∞ (radialIn n) := by
  have hl : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ℝ) ∞
      (fun v : punctured n => Real.log ‖v.val‖) := by
    intro v
    exact ((Real.contDiffAt_log).mpr (norm_ne_zero_iff.mpr v.property)).contMDiffAt.comp v
      ((punctured_norm_smooth n) v)
  have ht : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ℝ) ∞
      (fun v : punctured n => 2*Real.log ‖v.val‖) :=
    (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff).comp hl
  exact (normalize_smooth n).prodMk ht

/-- The actual global native diffeomorphism to punctured Euclidean space. -/
def sphereRadialDiffeomorph (n : ℕ) :
    (ReebUnitSphere n × ℝ) ≃ₘ⟮((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)),𝓘(ℝ,ReebSphereAmbient n)⟯ (punctured n) where
  toEquiv := {
    toFun := radialOut n
    invFun := radialIn n
    left_inv := radialIn_radialOut n
    right_inv := radialOut_radialIn n }
  contMDiff_toFun := radialOut_smooth n
  contMDiff_invFun := radialIn_smooth n

/-- The printed tau is literally log of the squared radius. -/
theorem log_squared_radius (n : ℕ) (v : punctured n) :
    (radialIn n v).2 = Real.log (‖v.val‖^2) := by
  change 2*Real.log ‖v.val‖ = Real.log (‖v.val‖^2)
  rw [Real.log_pow]
  norm_num

#print axioms sphereRadialDiffeomorph
end CannasHarness.Smooth.Ch11SphereRadialDiffeomorph
