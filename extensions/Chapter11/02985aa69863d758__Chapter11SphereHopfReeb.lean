import CannasHarness.Chapter11SpherePhaseRotation
import CannasHarness.Chapter11SmoothDeformationField

/-! # The exact native Hopf vector field is the Reeb field
Cannas print64/PDF72:b001: R=2 sum(x_i partial_yi-y_i partial_xi).
The actual smooth tangent section is the derivative of the actual phase flow;
its ambient image is proved to be2Jp, and both native Reeb identities follow.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SphereHopfReeb
open Ch11SpherePhaseRotation Ch11SphereCoordinateComplex Ch11SmoothDeformationField
  Ch11NativeSphereContact Ch11StandardSphereComplete
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩

def hopfField (n : ℕ) : SmoothVectorField (Model n) (ReebUnitSphere n) :=
  field (fun pt : ReebUnitSphere n × ℝ => phase n pt.2 pt.1) (phase_smooth n) (phase_zero n)

theorem hopfField_orbitDerivative (n : ℕ) (p : ReebUnitSphere n) :
    (hopfField n).atPoint p =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun t : ℝ => phase n t p) 0 (1 : ℝ) :=
  velocity_eq_orbitDerivative _ (phase_smooth n) p

/-- The actual inclusion pushes the intrinsic orbit derivative to2Jq at
every time, not only the initial point. -/
theorem push_orbitDerivative (n : ℕ) (p : ReebUnitSphere n) (t : ℝ) :
    push (n := 2*n+1) (phase n t p)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun s : ℝ => phase n s p) t (1 : ℝ)) =
      (2 : ℝ) • complexOperator n (phase n t p).val := by
  have hi : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun q : ReebUnitSphere n => q.val) := contMDiff_coe_sphere
  have hh := mfderiv_comp t (hi.mdifferentiableAt (by simp))
    ((orbit_smooth n p).mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hh (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hv
  change fderiv ℝ (fun s : ℝ => (phase n s p).val) t 1 = _ at hv
  rw [(ambient_hasDerivAt n p t).hasFDerivAt.fderiv] at hv
  exact hv.symm.trans (one_smul ℝ _)

/-- The exact literal ambient formula, including the factor2. -/
theorem push_hopfField (n : ℕ) (p : ReebUnitSphere n) :
    push (n := 2*n+1) p ((hopfField n).atPoint p) = (2 : ℝ) • complexOperator n p.val := by
  rw [hopfField_orbitDerivative]
  have h := push_orbitDerivative n p 0
  rw [phase_zero] at h
  exact h

/-- The exact two printed coordinate coefficients of the actual tangent field. -/
theorem hopfField_coordinate_formula (n : ℕ) (p : ReebUnitSphere n) (i : Fin (n+1)) :
    push (n := 2*n+1) p ((hopfField n).atPoint p) (xIndex n i) = -(2 * p.val (yIndex n i)) ∧
    push (n := 2*n+1) p ((hopfField n).atPoint p) (yIndex n i) = 2 * p.val (xIndex n i) := by
  constructor
  · rw [push_hopfField]
    simp only [PiLp.smul_apply,complexOperator_x,smul_eq_mul,mul_neg]
  · rw [push_hopfField]
    simp only [PiLp.smul_apply,complexOperator_y,smul_eq_mul]

/-- The actual field is the Reeb field of the literal original sphere form. -/
theorem hopfField_isReeb (n : ℕ) :
    IsReebVectorField
      (Form.pullback (E := Model n) (fun p : ReebUnitSphere n => p.val) (reebSphereAmbientForm n))
      (hopfField n) := by
  rw [ambientForm_eq_potential]
  change IsReebVectorField (contactForm (n := 2*n+1) (complexOperator n)) (hopfField n)
  intro p
  constructor
  · rw [contactForm_eval,push_hopfField,real_inner_smul_right,complexOperator_orthogonal,
      real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp p.property]
    norm_num
  · intro v
    rw [contactForm_exterior _ (complexOperator_skew n),push_hopfField,map_smul,
      complexOperator_square,real_inner_smul_left,inner_neg_left]
    have hp : inner ℝ p.val (push (n := 2*n+1) p v) = 0 := push_perp p v
    rw [hp]
    norm_num

/-- Every phase orbit solves the actual native autonomous ODE. -/
theorem orbit_velocity (n : ℕ) (p : ReebUnitSphere n) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun s : ℝ => phase n s p) t (1 : ℝ) =
      (hopfField n).atPoint (phase n t p) := by
  apply push_injective (n := 2*n+1) (phase n t p)
  exact (push_orbitDerivative n p t).trans (push_hopfField n (phase n t p)).symm

#print axioms hopfField_isReeb
#print axioms push_hopfField
end CannasHarness.Smooth.Ch11SphereHopfReeb
