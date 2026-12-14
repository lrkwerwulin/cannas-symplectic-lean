import CannasHarness.Chapter25ActualParticlePhaseDiagonalization

/-! The exact signed angular momentum, genuine phase-level homeomorphism
and preservation of the canonical nondegenerate real symplectic pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25Conifold

def angularOne (p : PlanarParticle) : ℝ :=
  p.1.re*p.2.im - p.2.re*p.1.im

def angularTwo (p : TwoPlanarParticles) : ℝ :=
  angularOne p.1 + angularOne p.2

def angularZeroLevel : Set TwoPlanarParticles := {p | angularTwo p = 0}
abbrev AngularZeroLevel := ↥angularZeroLevel

theorem particleDiag_angular (p : PlanarParticle) :
    Complex.normSq (particleDiag p).1 - Complex.normSq (particleDiag p).2 =
      -2 * angularOne p := by
  calc
    _ = (2*phaseScale^2)*(-2 * angularOne p) := by
      simp only [particleDiag,angularOne,Complex.normSq_apply]
      ring
    _ = _ := by rw [phaseScale_square,one_mul]

theorem twoParticlePhaseEquiv_signed_angular (p : TwoPlanarParticles) :
    rowSquare (twoParticlePhaseEquiv p).1 - rowSquare (twoParticlePhaseEquiv p).2 =
      -2 * angularTwo p := by
  change (Complex.normSq (particleDiag p.1).1 + Complex.normSq (particleDiag p.2).1) -
    (Complex.normSq (particleDiag p.1).2 + Complex.normSq (particleDiag p.2).2) =
    -2 * (angularOne p.1 + angularOne p.2)
  linarith [particleDiag_angular p.1,particleDiag_angular p.2]

theorem angular_zero_iff_balanced (p : TwoPlanarParticles) :
    angularTwo p = 0 ↔ twoParticlePhaseEquiv p ∈ balancedLevel := by
  change angularTwo p = 0 ↔
    rowSquare (twoParticlePhaseEquiv p).1 = rowSquare (twoParticlePhaseEquiv p).2
  constructor <;> intro h <;> linarith [twoParticlePhaseEquiv_signed_angular p]

theorem angularTwo_rotation (z : Circle) (p : TwoPlanarParticles) :
    angularTwo (twoParticleRotations.smul z p) = angularTwo p := by
  have h := twoParticlePhaseEquiv_signed_angular (twoParticleRotations.smul z p)
  rw [twoParticlePhaseEquiv_rotation] at h
  change rowSquare (scaleRow (z : ℂ) (twoParticlePhaseEquiv p).1) -
       rowSquare (scaleRow ((z : ℂ)⁻¹) (twoParticlePhaseEquiv p).2) = _ at h
  rw [rowSquare_scaleRow,rowSquare_scaleRow,Complex.normSq_inv,Circle.normSq_coe,
    inv_one,one_mul,one_mul] at h
  linarith [twoParticlePhaseEquiv_signed_angular p]

def angularZeroPhaseHomeomorph : AngularZeroLevel ≃ₜ BalancedLevel :=
  twoParticlePhaseEquiv.toHomeomorph.subtype angular_zero_iff_balanced

instance angularZeroRotationAction : MulAction Circle AngularZeroLevel where
  smul z p := ⟨twoParticleRotations.smul z p.val,(angularTwo_rotation z p.val).trans p.property⟩
  one_smul p := Subtype.ext (twoParticleRotations.one_smul p.val)
  mul_smul z w p := Subtype.ext (twoParticleRotations.mul_smul z w p.val)

theorem angularZeroPhaseHomeomorph_equivariant (z : Circle) (p : AngularZeroLevel) :
    angularZeroPhaseHomeomorph (z • p) = z • angularZeroPhaseHomeomorph p :=
  Subtype.ext (twoParticlePhaseEquiv_rotation z p.val)

/-- The real canonical symplectic pairing dq ∧ dp in one x=q+ip coordinate. -/
def planeSymp (z w : ℂ) : ℝ := z.re*w.im - z.im*w.re

def particleSymp (p q : PlanarParticle) : ℝ := planeSymp p.1 q.1 + planeSymp p.2 q.2

def canonicalFourPlaneSymp (p q : Mat) : ℝ := particleSymp p.1 q.1 + particleSymp p.2 q.2

theorem particleDiag_symplectic_pairing (p q : PlanarParticle) :
    particleSymp (particleDiag p) (particleDiag q) = particleSymp p q := by
  calc
    _ = (2*phaseScale^2)*(particleSymp p q) := by
      simp only [particleSymp,planeSymp,particleDiag]
      ring
    _ = _ := by rw [phaseScale_square,one_mul]

theorem twoParticlePhaseEquiv_symplectic_pairing (p q : TwoPlanarParticles) :
    canonicalFourPlaneSymp (twoParticlePhaseEquiv p) (twoParticlePhaseEquiv q) =
      canonicalFourPlaneSymp p q := by
  have h (a b : PlanarParticle) :
      planeSymp (particleDiag a).1 (particleDiag b).1 +
      planeSymp (particleDiag a).2 (particleDiag b).2 = particleSymp a b :=
    particleDiag_symplectic_pairing a b
  change (planeSymp (particleDiag p.1).1 (particleDiag q.1).1 +
      planeSymp (particleDiag p.2).1 (particleDiag q.2).1) +
    (planeSymp (particleDiag p.1).2 (particleDiag q.1).2 +
      planeSymp (particleDiag p.2).2 (particleDiag q.2).2) =
    particleSymp p.1 q.1 + particleSymp p.2 q.2
  linarith [h p.1 q.1,h p.2 q.2]

theorem canonicalFourPlaneSymp_real_bilinear (a : ℝ) (p q r : Mat) :
    canonicalFourPlaneSymp (p+q) r = canonicalFourPlaneSymp p r + canonicalFourPlaneSymp q r ∧
    canonicalFourPlaneSymp p (q+r) = canonicalFourPlaneSymp p q + canonicalFourPlaneSymp p r ∧
    canonicalFourPlaneSymp (a • p) q = a * canonicalFourPlaneSymp p q ∧
    canonicalFourPlaneSymp p (a • q) = a * canonicalFourPlaneSymp p q := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [canonicalFourPlaneSymp,particleSymp,planeSymp,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul]
    ring

theorem canonicalFourPlaneSymp_alternating (p : Mat) : canonicalFourPlaneSymp p p = 0 := by
  unfold canonicalFourPlaneSymp particleSymp planeSymp
  ring

private def rotateCanonicalJ (z : ℂ) : ℂ := ⟨-z.im,z.re⟩

theorem canonicalFourPlaneSymp_nondegenerate (p : Mat) :
    (∀ q, canonicalFourPlaneSymp p q = 0) → p = 0 := by
  intro h
  let Jp : Mat := ((rotateCanonicalJ p.1.1,rotateCanonicalJ p.1.2),
    (rotateCanonicalJ p.2.1,rotateCanonicalJ p.2.2))
  have he : canonicalFourPlaneSymp p Jp = frobSquare p := by
    simp only [Jp,canonicalFourPlaneSymp,particleSymp,planeSymp,rotateCanonicalJ,
      frobSquare,rowSquare,Complex.normSq_apply]
    ring
  exact (frobSquare_eq_zero_iff p).mp (he.symm.trans (h Jp))

#print axioms twoParticlePhaseEquiv_signed_angular
#print axioms angular_zero_iff_balanced
#print axioms angularTwo_rotation
#print axioms angularZeroPhaseHomeomorph_equivariant
#print axioms twoParticlePhaseEquiv_symplectic_pairing
#print axioms canonicalFourPlaneSymp_real_bilinear
#print axioms canonicalFourPlaneSymp_alternating
#print axioms canonicalFourPlaneSymp_nondegenerate
end CannasHarness.Smooth.Ch25Conifold
