import CannasHarness.Chapter25ActualParticleAngularSymplectic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25Conifold
namespace CannasHarness.Independent.Ch25ParticlePhase

private abbrev P := (ℂ × ℂ) × (ℂ × ℂ)
private def L (p : P) : ℝ :=
  (p.1.1.re*p.1.2.im - p.1.2.re*p.1.1.im) +
  (p.2.1.re*p.2.2.im - p.2.2.re*p.2.1.im)
private def W (p q : P) : ℝ :=
  ((p.1.1.re*q.1.1.im - p.1.1.im*q.1.1.re) +
   (p.1.2.re*q.1.2.im - p.1.2.im*q.1.2.re)) +
  ((p.2.1.re*q.2.1.im - p.2.1.im*q.2.1.re) +
   (p.2.2.re*q.2.2.im - p.2.2.im*q.2.2.re))
private def R (z : Circle) (p : ℂ × ℂ) : ℂ × ℂ :=
  let a := (z : ℂ).re
  let b := (z : ℂ).im
  (⟨a*p.1.re-b*p.2.re,a*p.1.im-b*p.2.im⟩,
   ⟨b*p.1.re+a*p.2.re,b*p.1.im+a*p.2.im⟩)

theorem literal_two_particle_rotation_diagonalization :
    ∃ E : P ≃L[ℝ] P,
      (∀ p : P, E p =
        (((p.1.1+Complex.I*p.1.2)/(Real.sqrt 2 : ℂ),
          (p.2.1+Complex.I*p.2.2)/(Real.sqrt 2 : ℂ)),
         ((p.1.1-Complex.I*p.1.2)/(Real.sqrt 2 : ℂ),
          (p.2.1-Complex.I*p.2.2)/(Real.sqrt 2 : ℂ)))) ∧
      (∀ (z : Circle) (p : P), E (R z p.1,R z p.2) =
        (((z : ℂ)*(E p).1.1,(z : ℂ)*(E p).1.2),
         (((z : ℂ)⁻¹)*(E p).2.1,((z : ℂ)⁻¹)*(E p).2.2))) ∧
      (∀ p : P, (Complex.normSq (E p).1.1 + Complex.normSq (E p).1.2) -
        (Complex.normSq (E p).2.1 + Complex.normSq (E p).2.2) = -2 * L p) ∧
      (∀ p q : P, W (E p) (E q) = W p q) := by
  exact ⟨twoParticlePhaseEquiv,twoParticlePhaseEquiv_formula,twoParticlePhaseEquiv_rotation,
    twoParticlePhaseEquiv_signed_angular,twoParticlePhaseEquiv_symplectic_pairing⟩

theorem literal_angular_zero_level_homeomorph :
    ∃ e : {p : P // L p = 0} ≃ₜ
        {p : P // Complex.normSq p.1.1 + Complex.normSq p.1.2 =
          Complex.normSq p.2.1 + Complex.normSq p.2.2},
      ∀ p, (e p).val =
        (((p.val.1.1+Complex.I*p.val.1.2)/(Real.sqrt 2 : ℂ),
          (p.val.2.1+Complex.I*p.val.2.2)/(Real.sqrt 2 : ℂ)),
         ((p.val.1.1-Complex.I*p.val.1.2)/(Real.sqrt 2 : ℂ),
          (p.val.2.1-Complex.I*p.val.2.2)/(Real.sqrt 2 : ℂ))) := by
  exact ⟨angularZeroPhaseHomeomorph,fun p => twoParticlePhaseEquiv_formula p.val⟩

#print axioms literal_two_particle_rotation_diagonalization
#print axioms literal_angular_zero_level_homeomorph
end CannasHarness.Independent.Ch25ParticlePhase
