import CannasHarness.Chapter25ActualFullBalancedConeFibers
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Native real planar-particle coordinates: each complex coordinate is
q + i p, so the real circle rotates the actual position and momentum
planes simultaneously. The two diagonal phases are explicit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open ComplexConjugate Function
namespace CannasHarness.Smooth.Ch25Conifold

abbrev PlanarParticle := ℂ × ℂ
abbrev TwoPlanarParticles := PlanarParticle × PlanarParticle

def phaseScale : ℝ := (Real.sqrt 2)⁻¹

theorem phaseScale_square : 2 * phaseScale^2 = 1 := by
  unfold phaseScale
  rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def particleDiag (p : PlanarParticle) : ℂ × ℂ :=
  (⟨phaseScale*(p.1.re-p.2.im),phaseScale*(p.1.im+p.2.re)⟩,
   ⟨phaseScale*(p.1.re+p.2.im),phaseScale*(p.1.im-p.2.re)⟩)

def particleUndo (p : ℂ × ℂ) : PlanarParticle :=
  (⟨phaseScale*(p.1.re+p.2.re),phaseScale*(p.1.im+p.2.im)⟩,
   ⟨phaseScale*(p.1.im-p.2.im),phaseScale*(p.2.re-p.1.re)⟩)

theorem particleDiag_complex_formula (p : PlanarParticle) :
    particleDiag p =
      ((p.1+Complex.I*p.2)/(Real.sqrt 2 : ℂ),
       (p.1-Complex.I*p.2)/(Real.sqrt 2 : ℂ)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [particleDiag,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,phaseScale] <;> ring

theorem particleUndo_particleDiag (p : PlanarParticle) : particleUndo (particleDiag p) = p := by
  apply Prod.ext
  · apply Complex.ext
    · simp only [particleDiag,particleUndo]
      linear_combination p.1.re * phaseScale_square
    · simp only [particleDiag,particleUndo]
      linear_combination p.1.im * phaseScale_square
  · apply Complex.ext
    · simp only [particleDiag,particleUndo]
      linear_combination p.2.re * phaseScale_square
    · simp only [particleDiag,particleUndo]
      linear_combination p.2.im * phaseScale_square

theorem particleDiag_particleUndo (p : ℂ × ℂ) : particleDiag (particleUndo p) = p := by
  apply Prod.ext
  · apply Complex.ext
    · simp only [particleDiag,particleUndo]
      linear_combination p.1.re * phaseScale_square
    · simp only [particleDiag,particleUndo]
      linear_combination p.1.im * phaseScale_square
  · apply Complex.ext
    · simp only [particleDiag,particleUndo]
      linear_combination p.2.re * phaseScale_square
    · simp only [particleDiag,particleUndo]
      linear_combination p.2.im * phaseScale_square

def particleDiagonalLinearEquiv : PlanarParticle ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun := particleDiag
  invFun := particleUndo
  left_inv := particleUndo_particleDiag
  right_inv := particleDiag_particleUndo
  map_add' p q := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [particleDiag,Prod.fst_add,Prod.snd_add,Complex.add_re,Complex.add_im] <;> ring
  map_smul' c p := by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [particleDiag,Prod.smul_fst,Prod.smul_snd,Complex.smul_re,Complex.smul_im,
        smul_eq_mul,RingHom.id_apply] <;> ring

/-- Arrange all rotation-weight +1 coordinates first and all -1 coordinates second. -/
def phaseRegroupEquiv : ((ℂ × ℂ) × (ℂ × ℂ)) ≃ₗ[ℝ] Mat where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twoParticlePhaseEquiv : TwoPlanarParticles ≃L[ℝ] Mat :=
  ((particleDiagonalLinearEquiv.prodCongr particleDiagonalLinearEquiv).trans
    phaseRegroupEquiv).toContinuousLinearEquiv

theorem twoParticlePhaseEquiv_formula (p : TwoPlanarParticles) :
    twoParticlePhaseEquiv p =
      (( (p.1.1+Complex.I*p.1.2)/(Real.sqrt 2 : ℂ),
         (p.2.1+Complex.I*p.2.2)/(Real.sqrt 2 : ℂ)),
       ( (p.1.1-Complex.I*p.1.2)/(Real.sqrt 2 : ℂ),
         (p.2.1-Complex.I*p.2.2)/(Real.sqrt 2 : ℂ))) := by
  change (((particleDiag p.1).1,(particleDiag p.2).1),
    ((particleDiag p.1).2,(particleDiag p.2).2)) = _
  rw [particleDiag_complex_formula,particleDiag_complex_formula]

/-- The actual real rotation simultaneously transforms (q_x,q_y) and (p_x,p_y). -/
def rotateParticle (z : Circle) (p : PlanarParticle) : PlanarParticle :=
  let c := (z : ℂ).re
  let s := (z : ℂ).im
  (⟨c*p.1.re-s*p.2.re,c*p.1.im-s*p.2.im⟩,
   ⟨s*p.1.re+c*p.2.re,s*p.1.im+c*p.2.im⟩)

theorem rotateParticle_one (p : PlanarParticle) : rotateParticle 1 p = p := by
  apply Prod.ext <;> apply Complex.ext <;> simp [rotateParticle]

theorem rotateParticle_mul (z w : Circle) (p : PlanarParticle) :
    rotateParticle (z*w) p = rotateParticle z (rotateParticle w p) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [rotateParticle,Circle.coe_mul,Complex.mul_re,Complex.mul_im] <;> ring

def rotateTwoParticles (z : Circle) (p : TwoPlanarParticles) : TwoPlanarParticles :=
  (rotateParticle z p.1,rotateParticle z p.2)

@[reducible] def twoParticleRotations : MulAction Circle TwoPlanarParticles where
  smul := rotateTwoParticles
  one_smul p := Prod.ext (rotateParticle_one p.1) (rotateParticle_one p.2)
  mul_smul z w p := Prod.ext (rotateParticle_mul z w p.1) (rotateParticle_mul z w p.2)

private theorem particleDiag_rotate_pos (z : Circle) (p : PlanarParticle) :
    (particleDiag (rotateParticle z p)).1 = (z : ℂ)*(particleDiag p).1 := by
  apply Complex.ext <;> simp only [particleDiag,rotateParticle,Complex.mul_re,Complex.mul_im] <;> ring

private theorem particleDiag_rotate_neg (z : Circle) (p : PlanarParticle) :
    (particleDiag (rotateParticle z p)).2 = ((z : ℂ)⁻¹)*(particleDiag p).2 := by
  rw [← Circle.coe_inv,Circle.coe_inv_eq_conj]
  apply Complex.ext <;> simp only [particleDiag,rotateParticle,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im] <;> ring

theorem twoParticlePhaseEquiv_rotation (z : Circle) (p : TwoPlanarParticles) :
    twoParticlePhaseEquiv (twoParticleRotations.smul z p) = phaseRows z (twoParticlePhaseEquiv p) := by
  change (((particleDiag (rotateParticle z p.1)).1,(particleDiag (rotateParticle z p.2)).1),
    ((particleDiag (rotateParticle z p.1)).2,(particleDiag (rotateParticle z p.2)).2)) =
    (((z : ℂ)*(particleDiag p.1).1,(z : ℂ)*(particleDiag p.2).1),
     (((z : ℂ)⁻¹)*(particleDiag p.1).2,((z : ℂ)⁻¹)*(particleDiag p.2).2))
  exact Prod.ext (Prod.ext (particleDiag_rotate_pos z p.1) (particleDiag_rotate_pos z p.2))
    (Prod.ext (particleDiag_rotate_neg z p.1) (particleDiag_rotate_neg z p.2))

#print axioms particleDiag_complex_formula
#print axioms particleDiagonalLinearEquiv
#print axioms twoParticlePhaseEquiv_formula
#print axioms rotateParticle_mul
#print axioms twoParticlePhaseEquiv_rotation
end CannasHarness.Smooth.Ch25Conifold
