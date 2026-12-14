import CannasHarness.Chapter25ActualHopfNativeCapConnection

/-! The chartwise exterior derivative of the same original radian Hopf
connection. This computes the actual cap potential in true stereographic
coordinates, and checks the agreement of the resulting two-forms using
the native differential on the original north-south overlap. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4950000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCapCurvature
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
  (bookRoundSphereDenominator bookRoundSphereDenominator_pos)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "D" => bookRoundSphereDenominator

def complexOrientedPairing (u v : ℂ) : ℝ := (conj u * v).im

private def complexOmegaRight (v : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (v • (Complex.conjCLE : ℂ →L[ℝ] ℂ))

private theorem complexOmegaRight_formula (v u : ℂ) :
    complexOmegaRight v u = complexOrientedPairing u v := by
  change (v * conj u).im = (conj u * v).im
  rw [mul_comm]

private def complexOmegaLeft (u : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (conj u • ContinuousLinearMap.id ℝ ℂ)

private theorem complexOmegaLeft_formula (u v : ℂ) :
    complexOmegaLeft u v = complexOrientedPairing u v := rfl

private theorem complexOmega_skew (u v : ℂ) :
    complexOrientedPairing v u = -complexOrientedPairing u v := by
  simp [complexOrientedPairing,Complex.mul_im]
  ring

private theorem complexOmega_det (w u v : ℂ) :
    (conj w * u).re * complexOrientedPairing w v -
      (conj w * v).re * complexOrientedPairing w u =
      Complex.normSq w * complexOrientedPairing u v := by
  simp only [complexOrientedPairing,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.normSq_apply]
  ring

/-- This is the real continuous linear covector occurring in either
original cap after reading the actual stereographic coordinate. -/
def actualHopfStereoPotential (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(D w)⁻¹) • complexOmegaLeft w

theorem actualHopfStereoPotential_apply (w v : ℂ) :
    actualHopfStereoPotential w v = -complexOrientedPairing w v / D w := by
  change -(D w)⁻¹ * complexOrientedPairing w v = _
  rw [div_eq_mul_inv]
  ring

theorem actualHopfCapPotential_native_stereo_pullback (i : Fin 2) (b : hopfCapOpen i)
    (v : TangentSpace IB b) :
    actualHopfCapPotential i b v = actualHopfStereoPotential (actualCapStereo i b.val)
      (show ℂ from mfderiv IB IB (fun x : hopfCapOpen i => actualCapStereo i x.val) b v) := by
  rw [actualHopfStereoPotential_apply]
  exact actualHopfCapPotential_stereo i b v

private def stereoDenDeriv (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (2*w.re) • Complex.reCLM + (2*w.im) • Complex.imCLM

private theorem stereoDenDeriv_apply (w u : ℂ) :
    stereoDenDeriv w u = 2 * (conj w * u).re := by
  simp [stereoDenDeriv,Complex.mul_re]
  ring

private theorem stereoDen_hasFDerivAt (w : ℂ) :
    HasFDerivAt D (stereoDenDeriv w) w := by
  have hr := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
  have hi := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
  have h := (hr.add hi).const_add (1 : ℝ)
  change HasFDerivAt (fun z : ℂ => 1 + (z.re*z.re + z.im*z.im)) (stereoDenDeriv w) w
  have he : (w.re • Complex.reCLM + w.re • Complex.reCLM) +
      (w.im • Complex.imCLM + w.im • Complex.imCLM) = stereoDenDeriv w := by
    apply ContinuousLinearMap.ext
    intro u
    simp [stereoDenDeriv]
    ring
  change HasFDerivAt (fun z : ℂ => 1 + (z.re*z.re + z.im*z.im))
    ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
      (w.im • Complex.imCLM + w.im • Complex.imCLM)) w at h
  rw [he] at h
  exact h

private theorem stereoPairPotential_hasFDerivAt (w v : ℂ) :
    HasFDerivAt (fun y : ℂ => actualHopfStereoPotential y v)
      ((-(D w)⁻¹) • complexOmegaRight v +
        (complexOrientedPairing w v * ((D w)^2)⁻¹) • stereoDenDeriv w) w := by
  let f : ℂ → ℝ := fun y => -(D y)⁻¹
  have hInv := hasFDerivAt_inv (bookRoundSphereDenominator_pos w).ne'
  have hInvD := (hInv.comp w (stereoDen_hasFDerivAt w)).neg
  have hd :
      -(ContinuousLinearMap.toSpanSingleton ℝ (-((D w)^2)⁻¹)).comp (stereoDenDeriv w) =
        ((D w)^2)⁻¹ • stereoDenDeriv w := by
    apply ContinuousLinearMap.ext
    intro u
    change -(stereoDenDeriv w u * (-((D w)^2)⁻¹)) =
      ((D w)^2)⁻¹ * stereoDenDeriv w u
    ring
  have df : HasFDerivAt f (((D w)^2)⁻¹ • stereoDenDeriv w) w := by
    rw [← hd]
    exact hInvD
  have h := df.mul ((complexOmegaRight v).hasFDerivAt (x := w))
  have hf : f * ⇑(complexOmegaRight v) = fun y : ℂ => actualHopfStereoPotential y v := by
    funext y
    change -(D y)⁻¹ * complexOmegaRight v y = -(D y)⁻¹ * complexOmegaLeft y v
    rw [complexOmegaRight_formula,complexOmegaLeft_formula]
  rw [hf] at h
  simpa only [f,complexOmegaRight_formula,smul_smul] using h

/-- The alternating derivative in the genuine open complex chart: the
two terms are derivatives against the constant coordinate vector fields. -/
def actualHopfStereoExterior (w u v : ℂ) : ℝ :=
  fderiv ℝ (fun y : ℂ => actualHopfStereoPotential y v) w u -
    fderiv ℝ (fun y : ℂ => actualHopfStereoPotential y u) w v

theorem actualHopfStereoExterior_formula (w u v : ℂ) :
    actualHopfStereoExterior w u v = -2 * complexOrientedPairing u v / (D w)^2 := by
  unfold actualHopfStereoExterior
  rw [(stereoPairPotential_hasFDerivAt w v).fderiv,(stereoPairPotential_hasFDerivAt w u).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    complexOmegaRight_formula,stereoDenDeriv_apply,complexOmega_skew u v]
  have hn : D w ≠ 0 := (bookRoundSphereDenominator_pos w).ne'
  calc
    _ = (-2 * D w * complexOrientedPairing u v +
      2 * ((conj w * u).re * complexOrientedPairing w v -
        (conj w * v).re * complexOrientedPairing w u)) / (D w)^2 := by
      field_simp [hn]
      ring
    _ = _ := by
      rw [complexOmega_det,show D w = 1 + Complex.normSq w from rfl]
      congr 1
      ring

theorem actualHopfStereoExterior_alt (w u : ℂ) :
    actualHopfStereoExterior w u u = 0 := by
  rw [actualHopfStereoExterior_formula]
  change -2 * (conj u * u).im / (D w)^2 = 0
  rw [mul_comm (conj u) u,Complex.mul_conj,Complex.ofReal_im,mul_zero,zero_div]

private def realOrientedArea : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- The genuine continuous bilinear curvature in each native stereo
target. It is alternating by the exact exterior formula. -/
def actualHopfStereoCurvature (w : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((-2 : ℝ) / (D w)^2) • realOrientedArea

theorem actualHopfStereoCurvature_is_exterior (w u v : ℂ) :
    actualHopfStereoCurvature w u v = actualHopfStereoExterior w u v := by
  rw [actualHopfStereoExterior_formula]
  change ((-2 : ℝ) / (D w)^2) * complexOrientedPairing u v = _
  rw [div_mul_eq_mul_div]

theorem actualHopfStereoCurvature_alt (w u : ℂ) :
    actualHopfStereoCurvature w u u = 0 := by
  rw [actualHopfStereoCurvature_is_exterior,actualHopfStereoExterior_alt]

theorem actualHopfStereoCurvature_eval_contDiff :
    ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => actualHopfStereoCurvature p.1 p.2.1 p.2.2) := by
  have hD : ContDiff ℝ ∞ D := by
    change ContDiff ℝ ∞ (fun w : ℂ => 1 + (w.re*w.re + w.im*w.im))
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hC : ContDiff ℝ ∞ (fun w : ℂ => (-2 : ℝ) / (D w)^2) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    exact contDiff_const.contDiffAt.div (hD.contDiffAt.pow 2)
      (pow_ne_zero 2 (bookRoundSphereDenominator_pos w).ne')
  have hcc : ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => (-2 : ℝ) / (D p.1)^2) :=
    hC.comp contDiff_fst
  have hO : ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => (conj p.2.1 * p.2.2).im) :=
    Complex.imCLM.contDiff.comp
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))
  change ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) =>
    ((-2 : ℝ) / (D p.1)^2) * (conj p.2.1 * p.2.2).im)
  exact hcc.mul hO

private theorem complexOmega_scl (k u v : ℂ) :
    complexOrientedPairing (k*u) (k*v) = Complex.normSq k * complexOrientedPairing u v := by
  change (conj (k*u) * (k*v)).im = _
  rw [map_mul,show (conj k*conj u)*(k*v) = (k*conj k)*(conj u * v) by ring,
    Complex.mul_conj]
  simp [Complex.mul_im,complexOrientedPairing]

private theorem stereoExterior_inv_result (w u v : ℂ) (hw : w ≠ 0) :
    actualHopfStereoExterior w⁻¹ (-(w⁻¹*w⁻¹)*u) (-(w⁻¹*w⁻¹)*v) =
      actualHopfStereoExterior w u v := by
  rw [actualHopfStereoExterior_formula,actualHopfStereoExterior_formula,complexOmega_scl,
    Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_inv]
  change -2 * ((Complex.normSq w)⁻¹ * (Complex.normSq w)⁻¹ * complexOrientedPairing u v) /
      (1+Complex.normSq w⁻¹)^2 = -2 * complexOrientedPairing u v / (1+Complex.normSq w)^2
  rw [Complex.normSq_inv]
  have hp : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hq : (1 + Complex.normSq w) ≠ 0 := by positivity
  field_simp [hp.ne', hq]
  ring

local notation "O" => actualHopfNativeCapOverlap 0 1

def actualNorthStereoOnOverlap (b : O) : ℂ := actualCapStereo 0 b.val
def actualSouthStereoOnOverlap (b : O) : ℂ := actualCapStereo 1 b.val

private theorem stereoOnOverlap_mul (b : O) :
    actualNorthStereoOnOverlap b * actualSouthStereoOnOverlap b = 1 := by
  let c := baseComplex b.val
  let t := baseHeight b.val
  have hn : 0 < 1+t := by
    have h := b.property.1
    change 0 < 1 + capSign 0 * t at h
    simpa [capSign] using h
  have hs : 0 < 1-t := by
    have h := b.property.2
    change 0 < 1 + capSign 1 * t at h
    simpa [capSign, ← sub_eq_add_neg] using h
  have hc : (1+t)*(1-t) = Complex.normSq c := by
    have h := original_round_radius b.val
    change Complex.normSq c + t^2 = 1 at h
    nlinarith
  change actualCapStereo 0 b.val * actualCapStereo 1 b.val = 1
  rw [actualCapStereo_formula 0 b.val,actualCapStereo_formula 1 b.val]
  have hz : (1 : Fin 2) ≠ 0 := by decide
  simp [capNumerator,capSign,hz,← sub_eq_add_neg]
  change c / (1 + (t : ℂ)) * (conj c / (1 - (t : ℂ))) = 1
  have hplus : (1 + (t : ℂ)) = ((1+t : ℝ) : ℂ) := by norm_cast
  have hminus : (1 - (t : ℂ)) = ((1-t : ℝ) : ℂ) := by norm_cast
  rw [hplus,hminus,div_mul_div_comm,← Complex.ofReal_mul,Complex.mul_conj,← hc]
  exact div_self (Complex.ofReal_ne_zero.mpr (mul_ne_zero hn.ne' hs.ne'))

theorem actualHopfOverlapStereo_inverse (b : O) :
    actualSouthStereoOnOverlap b = (actualNorthStereoOnOverlap b)⁻¹ := by
  have h := stereoOnOverlap_mul b
  have hne : actualNorthStereoOnOverlap b ≠ 0 := by
    intro hc
    rw [hc,zero_mul] at h
    exact zero_ne_one h
  exact (mul_eq_one_iff_eq_inv₀ hne).1 ((mul_comm _ _).trans h)

private theorem northStereo_contMDiff : ContMDiff IB IB ∞ actualNorthStereoOnOverlap := by
  have hO : O ≤ hopfCapOpen 0 := fun _ h => h.1
  have h : ContMDiff (M' := ↥(hopfCapOpen 0)) IB IB ∞ (actualHopfOverlapLeft 0 1) :=
    contMDiff_inclusion hO
  exact (actualCapStereo_contMDiff 0).comp h

private def nativeStereoVelocity {b : O} (f : O → ℂ) (u : TangentSpace IB b) : ℂ :=
  mfderiv IB IB f b u

theorem actualHopfOverlapStereo_inverse_derivative (b : O) (v : TangentSpace IB b) :
    nativeStereoVelocity actualSouthStereoOnOverlap v =
      -((actualNorthStereoOnOverlap b)⁻¹ * (actualNorthStereoOnOverlap b)⁻¹) *
        nativeStereoVelocity actualNorthStereoOnOverlap v := by
  have hne : actualNorthStereoOnOverlap b ≠ 0 := by
    intro hc
    have h := stereoOnOverlap_mul b
    rw [hc,zero_mul] at h
    exact zero_ne_one h
  have h := hasFDerivAt_inv' (𝕜 := ℝ) hne
  have hA : MDifferentiableAt IB IB (Inv.inv : ℂ → ℂ) (actualNorthStereoOnOverlap b) :=
    h.hasMFDerivAt.mdifferentiableAt
  have hB := northStereo_contMDiff.mdifferentiableAt (x := b) (by simp)
  have he : actualSouthStereoOnOverlap = (Inv.inv : ℂ → ℂ) ∘ actualNorthStereoOnOverlap :=
    funext actualHopfOverlapStereo_inverse
  unfold nativeStereoVelocity
  rw [he,mfderiv_comp_apply b hA hB v,mfderiv_eq_fderiv,h.fderiv]
  let a := (actualNorthStereoOnOverlap b)⁻¹
  let x : ℂ := mfderiv IB IB actualNorthStereoOnOverlap b v
  change -(a*x*a) = -(a*a)*x
  ring

/-- Same native tangent vectors on the original common base give the
same curvature, evaluated by the actual differentials of both charts. -/
theorem actualHopfOverlapStereo_curvature (b : O) (u v : TangentSpace IB b) :
    actualHopfStereoExterior (actualSouthStereoOnOverlap b)
      (nativeStereoVelocity actualSouthStereoOnOverlap u)
      (nativeStereoVelocity actualSouthStereoOnOverlap v) =
    actualHopfStereoExterior (actualNorthStereoOnOverlap b)
      (nativeStereoVelocity actualNorthStereoOnOverlap u)
      (nativeStereoVelocity actualNorthStereoOnOverlap v) := by
  have hne : actualNorthStereoOnOverlap b ≠ 0 := by
    intro hc
    have h := stereoOnOverlap_mul b
    rw [hc,zero_mul] at h
    exact zero_ne_one h
  rw [actualHopfOverlapStereo_inverse_derivative b u,actualHopfOverlapStereo_inverse_derivative b v,
    actualHopfOverlapStereo_inverse b]
  exact stereoExterior_inv_result _ _ _ hne

theorem actualHopfOverlapStereo_curvature_bilinear (b : O) (u v : TangentSpace IB b) :
    actualHopfStereoCurvature (actualSouthStereoOnOverlap b)
      (nativeStereoVelocity actualSouthStereoOnOverlap u)
      (nativeStereoVelocity actualSouthStereoOnOverlap v) =
    actualHopfStereoCurvature (actualNorthStereoOnOverlap b)
      (nativeStereoVelocity actualNorthStereoOnOverlap u)
      (nativeStereoVelocity actualNorthStereoOnOverlap v) := by
  simp only [actualHopfStereoCurvature_is_exterior]
  exact actualHopfOverlapStereo_curvature b u v

#print axioms actualHopfCapPotential_native_stereo_pullback
#print axioms actualHopfStereoExterior_formula
#print axioms actualHopfStereoExterior_alt
#print axioms actualHopfOverlapStereo_inverse
#print axioms actualHopfOverlapStereo_inverse_derivative
#print axioms actualHopfOverlapStereo_curvature_bilinear
#print axioms actualHopfStereoCurvature_eval_contDiff
#print axioms actualHopfStereoCurvature_alt
end CannasHarness.Chapter25ActualHopfNativeCapCurvature
