import CannasHarness.Chapter16ActualHW12CP1AffineFSCoordinate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-! On the literal normalized complex affine line, the true derivative of
(r,θ) ↦ r(cos θ+i sin θ) sends the ordered radial/angular basis to a
pair of determinant +r. Its closed rectangle image is the actual disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section

open Set Function
open scoped ContDiff
namespace CannasHarness.Ch16HW12Log

local notation "V" => HW12ChartCoord 0

def hw12CP1PolarRay (θ : ℝ) : V :=
  Real.cos θ • (fun _ : Fin 1 => (1 : ℂ)) + Real.sin θ • (fun _ : Fin 1 => Complex.I)

def hw12CP1PolarRayPrime (θ : ℝ) : V :=
  (-Real.sin θ) • (fun _ : Fin 1 => (1 : ℂ)) + Real.cos θ • (fun _ : Fin 1 => Complex.I)

private theorem hw12CP1PolarExp (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private def hw12CP1PolarLine : ℂ →L[ℝ] V :=
  ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℂ)

theorem hw12CP1PolarRay_hasDerivAt (θ : ℝ) :
    HasDerivAt hw12CP1PolarRay (hw12CP1PolarRayPrime θ) θ := by
  have hR : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt
  have hE : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    simpa only [one_mul] using (hR.mul_const Complex.I).cexp
  let L := hw12CP1PolarLine
  have hL : HasFDerivAt (L : ℂ → V) L (Complex.exp ((θ : ℂ) * Complex.I)) :=
    ContinuousLinearMap.hasFDerivAt L
  have h := hL.comp_hasDerivAt θ hE
  have hf : (fun t : ℝ => L (Complex.exp ((t : ℂ) * Complex.I))) = hw12CP1PolarRay := by
    funext t j
    change Complex.exp ((t : ℂ) * Complex.I) =
      Real.cos t • (1 : ℂ) + Real.sin t • Complex.I
    rw [hw12CP1PolarExp]
    simp [Complex.real_smul]
  have hD : L (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) = hw12CP1PolarRayPrime θ := by
    funext j
    change Complex.exp ((θ : ℂ) * Complex.I) * Complex.I =
      (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I
    rw [hw12CP1PolarExp]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
  change HasDerivAt (fun t : ℝ => L (Complex.exp ((t : ℂ) * Complex.I)))
    (L (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ at h
  rw [hf, hD] at h
  exact h

def hw12CP1PolarPoint (p : ℝ × ℝ) : V := p.1 • hw12CP1PolarRay p.2

def hw12CP1PolarJet (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] V :=
  p.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (hw12CP1PolarRayPrime p.2)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (hw12CP1PolarRay p.2)

theorem hw12CP1PolarPoint_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt hw12CP1PolarPoint (hw12CP1PolarJet p) p := by
  let D := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hd : HasFDerivAt (Prod.snd : (ℝ × ℝ) → ℝ) D p := D.hasFDerivAt
  have hb : HasFDerivAt (Prod.fst : (ℝ × ℝ) → ℝ) B p := B.hasFDerivAt
  have hc := (hw12CP1PolarRay_hasDerivAt p.2).hasFDerivAt.comp p hd
  have hc' : HasFDerivAt (fun q : ℝ × ℝ => hw12CP1PolarRay q.2)
      (D.smulRight (hw12CP1PolarRayPrime p.2)) p := hc
  exact hb.fun_smul hc'

theorem hw12CP1PolarJet_radial (p : ℝ × ℝ) :
    hw12CP1PolarJet p (1,0) = hw12CP1PolarRay p.2 := by
  change p.1 • ((0 : ℝ) • hw12CP1PolarRayPrime p.2) + (1 : ℝ) • hw12CP1PolarRay p.2 = _
  simp

theorem hw12CP1PolarJet_angular (p : ℝ × ℝ) :
    hw12CP1PolarJet p (0,1) = p.1 • hw12CP1PolarRayPrime p.2 := by
  change p.1 • ((1 : ℝ) • hw12CP1PolarRayPrime p.2) + (0 : ℝ) • hw12CP1PolarRay p.2 = _
  simp

theorem hw12CP1PolarRay_coord (θ : ℝ) (j : Fin 1) :
    hw12CP1PolarRay θ j = ⟨Real.cos θ, Real.sin θ⟩ := by
  change (Real.cos θ) • (1 : ℂ) + (Real.sin θ) • Complex.I = _
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, Complex.I_re,
      mul_one, mul_zero, add_zero]
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.one_im, Complex.I_im,
      mul_one, mul_zero, zero_add]

theorem hw12CP1PolarRayPrime_coord (θ : ℝ) (j : Fin 1) :
    hw12CP1PolarRayPrime θ j = ⟨-Real.sin θ, Real.cos θ⟩ := by
  change (-Real.sin θ) • (1 : ℂ) + (Real.cos θ) • Complex.I = _
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, Complex.I_re,
      mul_one, mul_zero, add_zero]
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.one_im, Complex.I_im,
      mul_one, mul_zero, zero_add]

theorem hw12CP1PolarPoint_coord (p : ℝ × ℝ) (j : Fin 1) :
    hw12CP1PolarPoint p j = ⟨p.1 * Real.cos p.2, p.1 * Real.sin p.2⟩ := by
  change p.1 • hw12CP1PolarRay p.2 j = _
  rw [hw12CP1PolarRay_coord]
  apply Complex.ext
  · simp
  · simp

theorem hw12CP1PolarPoint_normSq (p : ℝ × ℝ) :
    Complex.normSq (hw12CP1PolarPoint p 0) = p.1 ^ 2 := by
  rw [hw12CP1PolarPoint_coord, Complex.normSq_apply]
  change (p.1 * Real.cos p.2) * (p.1 * Real.cos p.2) +
    (p.1 * Real.sin p.2) * (p.1 * Real.sin p.2) = p.1^2
  linear_combination p.1^2 * Real.cos_sq_add_sin_sq p.2

theorem hw12CP1PolarPoint_norm (p : ℝ × ℝ) (hr : 0 ≤ p.1) :
    ‖hw12CP1PolarPoint p 0‖ = p.1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [Complex.sq_norm, hw12CP1PolarPoint_normSq]

theorem hw12CP1PolarPoint_den (p : ℝ × ℝ) :
    hw12CP1den (hw12CP1PolarPoint p) = p.1^2 + 1 := by
  change (hw12CP1PolarPoint p 0).re ^ 2 + (hw12CP1PolarPoint p 0).im ^ 2 + 1 = _
  rw [hw12CP1PolarPoint_coord]
  change (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 + 1 = p.1^2 + 1
  linear_combination p.1^2 * Real.cos_sq_add_sin_sq p.2

theorem hw12CP1PolarPoint_disk_image (R : ℝ) :
    hw12CP1PolarPoint '' (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) =
      {z : V | ‖z 0‖ ≤ R} := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    change ‖hw12CP1PolarPoint p 0‖ ≤ R
    rw [hw12CP1PolarPoint_norm p hp.1.1]
    exact hp.1.2
  · intro hz
    let p := (‖z 0‖, Complex.arg (z 0))
    refine ⟨p, ⟨⟨norm_nonneg _, hz⟩, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩, ?_⟩
    funext k
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst k
    rw [hw12CP1PolarPoint_coord]
    apply Complex.ext
    · exact Complex.norm_mul_cos_arg (z 0)
    · exact Complex.norm_mul_sin_arg (z 0)

def hw12CP1PolarRadialDensity (r : ℝ) : ℝ := r / (r^2 + 1)^2

def hw12CP1AmbientSignedPolarDensity (p : ℝ × ℝ) : ℝ :=
  (hw12ActualAmbientFS (hw12CP1PolarPoint p)).compContinuousLinearMap
    (fderiv ℝ hw12CP1PolarPoint p) ![(1,0),(0,1)]

theorem hw12CP1AmbientSignedPolarDensity_eq (p : ℝ × ℝ) :
    hw12CP1AmbientSignedPolarDensity p = hw12CP1PolarRadialDensity p.1 := by
  unfold hw12CP1AmbientSignedPolarDensity
  rw [(hw12CP1PolarPoint_hasFDerivAt p).fderiv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have ht : hw12CP1PolarJet p ∘ (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) =
      ![hw12CP1PolarRay p.2,p.1 • hw12CP1PolarRayPrime p.2] := by
    funext k
    fin_cases k
    · exact hw12CP1PolarJet_radial p
    · exact hw12CP1PolarJet_angular p
  rw [ht, hw12CP1FS_eval, hw12CP1PolarPoint_den]
  change ((hw12CP1PolarRay p.2 0).re * (p.1 • hw12CP1PolarRayPrime p.2 0).im -
      (hw12CP1PolarRay p.2 0).im * (p.1 • hw12CP1PolarRayPrime p.2 0).re) /
        (p.1 ^ 2 + 1)^2 = _
  rw [hw12CP1PolarRay_coord, hw12CP1PolarRayPrime_coord]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hnum : Real.cos p.2 * (p.1 * Real.cos p.2) -
      Real.sin p.2 * (p.1 * -Real.sin p.2) = p.1 := by
    linear_combination p.1 * Real.cos_sq_add_sin_sq p.2
  exact congrArg (fun t : ℝ => t / (p.1 ^ 2 + 1)^2) hnum

#print axioms hw12CP1PolarRay_hasDerivAt
#print axioms hw12CP1PolarPoint_hasFDerivAt
#print axioms hw12CP1PolarPoint_den
#print axioms hw12CP1PolarPoint_disk_image
#print axioms hw12CP1AmbientSignedPolarDensity_eq

end CannasHarness.Ch16HW12Log
