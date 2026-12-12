import CannasHarness.Chapter26ActualHW20AffineKernelPullback

/-! Original normalized infinitesimal moment component on the
homogeneous ray. The actual differential and the sign in its contraction
are proved before any projective manifold assembly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "IP" => inner ℂ

/-- The signed component compatible with the convention dH = i_X ω. -/
def rayHamiltonian (X : V →L[ℂ] V) (z : V) : ℝ :=
  -(1/2) * (IP z (X z)).im / bookSquareNorm z

theorem rayHamiltonian_const_scale (X : V →L[ℂ] V) (c : ℂ) (z : V)
    (hc : c ≠ 0) (hz : z ≠ 0) :
    rayHamiltonian X (c • z) = rayHamiltonian X z := by
  rw [rayHamiltonian,rayHamiltonian,X.map_smul,bookComplexInner_pair_scale,
    bookSquareNorm_smul_complex,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have h1 : ‖c‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  field_simp [h1,bookSquareNorm_ne hz]

theorem rayHamiltonian_differentiableAt (X : V →L[ℂ] V) (z : V) (hz : z ≠ 0) :
    DifferentiableAt ℝ (rayHamiltonian X) z := by
  let C : V →L[ℝ] V := X.restrictScalars ℝ
  have hc := Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).inner ℂ C.hasFDerivAt)
  have hd : DifferentiableAt ℝ (fun y : V => (IP y (X y)).im) z := hc.differentiableAt
  have hinv := (hasFDerivAt_inv (x := bookSquareNorm z) (bookSquareNorm_ne hz)).comp z
    (bookSquareNorm_hasFDerivAt z)
  have he : rayHamiltonian X =
      (fun y : V => -(1/2:ℝ) * (IP y (X y)).im) * (fun y : V => (bookSquareNorm y)⁻¹) := by
    funext y
    exact div_eq_mul_inv _ _
  rw [he]
  exact (hd.const_mul (-(1/2):ℝ)).mul hinv.differentiableAt

/-- Exact actual derivative on the punctured vector space, before
skew Hermitian cancellation is applied. -/
theorem rayHamiltonian_jet (X : V →L[ℂ] V) (z v : V) (hz : z ≠ 0) :
    fderiv ℝ (rayHamiltonian X) z v =
      (IP z (X z)).im * (IP z v).re / (bookSquareNorm z)^2 -
        (IP z (X v) + IP v (X z)).im / (2 * bookSquareNorm z) := by
  let C : V →L[ℝ] V := X.restrictScalars ℝ
  let D : V →L[ℝ] ℝ := bookSquareNormD z
  let B : ℝ →L[ℝ] ℝ := toSpanSingleton ℝ (-((bookSquareNorm z)^2)⁻¹)
  let N : V → ℝ := fun y => (IP y (X y)).im
  have hi := (hasFDerivAt_inv (x := bookSquareNorm z) (bookSquareNorm_ne hz)).comp z
    (bookSquareNorm_hasFDerivAt z)
  change HasFDerivAt (fun y : V => (bookSquareNorm y)⁻¹) (B.comp D) z at hi
  have hn := Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).inner ℂ C.hasFDerivAt)
  let DN : V →L[ℝ] ℝ := Complex.imCLM.comp
    ((fderivInnerCLM ℂ (z,X z)).comp ((ContinuousLinearMap.id ℝ V).prod C))
  change HasFDerivAt N DN z at hn
  have hp := (hi.mul hn).const_mul (-(1/2):ℝ)
  let J : V →L[ℝ] ℝ := (-(1/2):ℝ) •
    ((bookSquareNorm z)⁻¹ • DN + N z • B.comp D)
  have H : HasFDerivAt (rayHamiltonian X) J z := by
    apply hp.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    change rayHamiltonian X y = -(1/2:ℝ) * ((bookSquareNorm y)⁻¹ * N y)
    rw [rayHamiltonian,div_eq_mul_inv]
    change -(1/2:ℝ) * N y * (bookSquareNorm y)⁻¹ =
      -(1/2:ℝ) * ((bookSquareNorm y)⁻¹ * N y)
    ring
  rw [H.fderiv]
  change (-(1/2:ℝ)) * ((bookSquareNorm z)⁻¹ * (IP z (X v) + IP v (X z)).im +
     (IP z (X z)).im * (bookSquareNormD z v * -((bookSquareNorm z)^2)⁻¹)) = _
  rw [bookSquareNormD_apply]
  field_simp [bookSquareNorm_ne hz]
  ring

/-- True projective contraction in homogeneous coordinates: it is
the affine Fubini--Study contraction after the previous atlas comparison. -/
theorem rayHamiltonian_homogeneous_FS (X : V →L[ℂ] V) (z v : V) (hz : z ≠ 0)
    (skew : ∀ a b : V, IP (X a) b = - IP a (X b)) :
    fderiv ℝ (rayHamiltonian X) z v = (homogeneousKernel z (X z) v).im := by
  have hN : (IP z (X v) + IP v (X z)).im = -(2 * (IP (X z) v).im) := by
    have hS : IP z (X v) = - IP (X z) v := by rw [skew z v,neg_neg]
    have hc : IP v (X z) = conj (IP (X z) v) := (inner_conj_symm _ _).symm
    rw [hS,hc,Complex.add_im,Complex.neg_im,Complex.conj_im]
    ring
  have hR : (IP (X z) z).re = 0 := by
    have h := congrArg Complex.re (skew z z)
    have he : (IP z (X z)).re = (IP (X z) z).re := inner_re_symm (𝕜 := ℂ) z (X z)
    rw [Complex.neg_re,he] at h
    linarith
  have hI : (IP (X z) z).im = -(IP z (X z)).im := by rw [skew z z,Complex.neg_im]
  rw [rayHamiltonian_jet X z v hz,hN,homogeneousKernel,Complex.sub_im,
    Complex.div_ofReal_im,← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.mul_im,hR,hI]
  field_simp [bookSquareNorm_ne hz]
  ring

theorem rayHamiltonian_actual_chart_FS {n : ℕ} (i : Fin (n+1))
    (X : EuclideanSpace ℂ (Fin (n+1)) →L[ℂ] EuclideanSpace ℂ (Fin (n+1)))
    (z v : EuclideanSpace ℂ (Fin (n+1))) (hi : z i ≠ 0)
    (skew : ∀ a b, IP (X a) b = - IP a (X b)) :
    fderiv ℝ (rayHamiltonian X) z v =
      (bookAffineFSKernel (bookDehomog i z) (fderiv ℝ (bookDehomog i) z (X z))
        (fderiv ℝ (bookDehomog i) z v)).im := by
  rw [rayHamiltonian_homogeneous_FS X z v (pivot_ne_zero_ambient i z hi) skew,
    bookDehomog_real_affine_kernel i z (X z) v hi]

#print axioms rayHamiltonian_const_scale
#print axioms rayHamiltonian_differentiableAt
#print axioms rayHamiltonian_jet
#print axioms rayHamiltonian_homogeneous_FS
#print axioms rayHamiltonian_actual_chart_FS
end CannasHarness.Smooth.Ch26HW20Hopf
