import CannasHarness.CodexAIGCUnnumbered15CP1Sphere
import CannasHarness.CodexAIGCUnnumbered16ProjectiveKahler

/-! Homework 12 item 7, printed p. 97, PDF105:b013–b016.
Signed pullback of the outward sphere area form, with the normalized
stereographic projection and its factor 4. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ComplexConjugate
open Set Metric

namespace CannasHarness.Smooth.Ch16CP1SphereArea

open Ch15CP1Sphere Ch15ProjectiveCharts Ch16CP1GlobalArea
open Ch15CoordinateExtDeriv Ch16CP1AffineArea Ch16ProjectiveFSDescent Ch16LocalFSKahler
local notation "E" => SphereAmbient
local notation "S" => UnitSphere
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "P" => CP 1
local notation "X" => Ch15Chart 1

private def prodE : E ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
private def realE : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp prodE.toContinuousLinearMap)
private def imagE : E →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp prodE.toContinuousLinearMap)
private def heightE : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp prodE.toContinuousLinearMap

private def realWedge (a b : E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (orderedWedge 2 ![Complex.ofRealCLM.comp a, Complex.ofRealCLM.comp b])

private theorem realWedge_eval (a b : E →L[ℝ] ℝ) (u v : E) :
    realWedge a b ![u,v] = a u * b v - b u * a v := by
  change (orderedWedge 2 ![Complex.ofRealCLM.comp a, Complex.ofRealCLM.comp b] ![u,v]).re = _
  rw [orderedWedge_apply_det, Matrix.det_fin_two]
  simp [Complex.mul_re, Complex.sub_re]

/-- At a point p of the ambient Euclidean space: det(p,u,v), the contraction
of the oriented Cartesian volume form with the position vector. -/
def ambientArea (p : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  realE p • realWedge imagE heightE +
  imagE p • realWedge heightE realE +
  heightE p • realWedge realE imagE

theorem ambientArea_eval (p u v : E) :
    ambientArea p ![u,v] =
      realE p * (imagE u * heightE v - heightE u * imagE v) +
      imagE p * (heightE u * realE v - realE u * heightE v) +
      heightE p * (realE u * imagE v - imagE u * realE v) := by
  simp only [ambientArea, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, realWedge_eval]

/-- Standard outward area form: on the unit sphere the position vector is the
outward unit normal. -/
def outwardArea : Form V S 2 :=
  Form.pullback (fun p : S => p.val) (ambientArea : Form SphereAmbient SphereAmbient 2)

/-- The oriented version of V54: the antipode corrects its orientation so the
affine origin is the north pole. -/
def orientedProjectiveToSphere (p : P) : S := -projectiveToSphere p

def orientedNorthChart (z : ℂ) : S := -northChart z
def orientedSouthChart (z : ℂ) : S := -southChart z

private def den (z : ℂ) : ℝ := z.re^2 + z.im^2 + 1
private theorem den_ne (z : ℂ) : den z ≠ 0 := by unfold den; positivity

/-- Explicit oriented inverse stereographic map into the ambient Cartesian space. -/
def orientedNorthAmbient (z : ℂ) : E :=
  WithLp.toLp 2
    (- ((2 / den z : ℝ) • z), (1 - z.re^2 - z.im^2) / den z)

private theorem stereoRawFormula (z : ℂ) (a : ℝ) {A : E}
    (hA : WithLp.ofLp A = (0,a)) (hAn : ‖A‖ = 1) (w : (ℝ ∙ A)ᗮ)
    (hw : WithLp.ofLp w.val = ((2 : ℝ) • z,0)) :
    WithLp.ofLp (stereoInvFun hAn w).val =
      ((2 / (‖z‖^2+1) : ℝ) • z, ((‖z‖^2-1)/(‖z‖^2+1))*a) := by
  have hnorm : ‖w‖^2 = 4 * ‖z‖^2 := by
    change ‖w.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp w.val).1‖^2 + ‖(WithLp.ofLp w.val).2‖^2 = _
    rw [hw]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [stereoInvFun_apply, hnorm]
  have hn : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hn' : 4 * ‖z‖^2 + 4 ≠ 0 := by positivity
  change (4 * ‖z‖ ^ 2 + 4)⁻¹ •
    ((4 : ℝ) • WithLp.ofLp w.val + (4 * ‖z‖ ^ 2 - 4) • WithLp.ofLp A) = _
  rw [hA, hw]
  apply Prod.ext
  · change (4 * ‖z‖^2 + 4)⁻¹ • ((4 : ℝ) • ((2 : ℝ) • z) +
        (4 * ‖z‖^2 - 4) • (0 : ℂ)) = _
    rw [smul_zero, add_zero, smul_smul, smul_smul]
    congr 1
    field_simp
  · change (4 * ‖z‖^2 + 4)⁻¹ * (4 * 0 + (4 * ‖z‖^2 - 4) * a) = _
    field_simp
    ring

private theorem northRawFormula (z : ℂ) :
    WithLp.ofLp (northChart z).val =
      ((2 / (‖z‖^2+1) : ℝ) • z, (‖z‖^2-1)/(‖z‖^2+1)) := by
  unfold northChart
  exact (stereoRawFormula z 1 rfl _ _ rfl).trans (by rw [mul_one])

private theorem southRawFormula (z : ℂ) :
    WithLp.ofLp (southChart z).val =
      ((2 / (‖z‖^2+1) : ℝ) • conj z, -((‖z‖^2-1)/(‖z‖^2+1))) := by
  unfold southChart
  exact (stereoRawFormula (conj z) (-1) rfl _ _ rfl).trans (by rw [Complex.norm_conj, mul_neg_one])

theorem orientedNorthChart_ambient (z : ℂ) :
    (orientedNorthChart z).val = orientedNorthAmbient z := by
  apply prodE.injective
  change -(WithLp.ofLp (northChart z).val) = _
  rw [northRawFormula, Complex.sq_norm, Complex.normSq_apply]
  change (- ((2 / (z.re*z.re + z.im*z.im + 1) : ℝ) • z),
    - ((z.re*z.re + z.im*z.im - 1)/(z.re*z.re + z.im*z.im + 1))) = _
  unfold orientedNorthAmbient den
  apply Prod.ext
  · change - ((2 / (z.re*z.re + z.im*z.im + 1) : ℝ) • z) =
      - ((2 / (z.re^2 + z.im^2 + 1) : ℝ) • z)
    simp only [pow_two]
  · change - ((z.re*z.re + z.im*z.im - 1)/(z.re*z.re + z.im*z.im + 1)) = _
    simp only [pow_two, ← neg_div]
    congr 1
    ring

#print axioms ambientArea_eval
#print axioms orientedNorthChart_ambient


private theorem realE_graph (z : ℂ) : realE (orientedNorthAmbient z) = (-2 * z.re) / den z := by
  change (- ((2 / den z : ℝ) • z)).re = _
  rw [Complex.neg_re, Complex.smul_re]
  ring

private theorem imagE_graph (z : ℂ) : imagE (orientedNorthAmbient z) = (-2 * z.im) / den z := by
  change (- ((2 / den z : ℝ) • z)).im = _
  rw [Complex.neg_im, Complex.smul_im]
  ring

private theorem heightE_graph (z : ℂ) : heightE (orientedNorthAmbient z) = (2 - den z) / den z := by
  change (1 - z.re^2 - z.im^2) / den z = (2 - den z) / den z
  unfold den
  congr 1
  ring

private theorem den_smooth : ContDiff ℝ ∞ den :=
  ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add contDiff_const

private theorem northAmbient_smooth : ContDiff ℝ ∞ orientedNorthAmbient := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => 2 / den z) :=
    contDiff_const.div den_smooth den_ne
  have hz : ContDiff ℝ ∞ (fun z : ℂ => - ((2 / den z : ℝ) • z)) :=
    (hc.smul contDiff_id).neg
  have hh : ContDiff ℝ ∞ (fun z : ℂ => (1 - z.re^2 - z.im^2) / den z) :=
    ((contDiff_const.sub (Complex.reCLM.contDiff.pow 2)).sub (Complex.imCLM.contDiff.pow 2)).div
      den_smooth den_ne
  exact prodE.symm.contDiff.comp (hz.prodMk hh)

private def denD (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM

private theorem den_hasFDerivAt (z : ℂ) : HasFDerivAt den (denD z) z := by
  have hr := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have hi := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  have h : ((2 • Complex.reCLM z ^ (2 - 1)) • Complex.reCLM +
      (2 • Complex.imCLM z ^ (2 - 1)) • Complex.imCLM : ℂ →L[ℝ] ℝ) = denD z := by
    simp [denD, two_mul]
  exact ((hr.add hi).add_const (1 : ℝ)).congr_fderiv h

private theorem den_inv_hasFDerivAt (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (den w)⁻¹) ((-((den z)^2)⁻¹) • denD z) z := by
  apply ((hasFDerivAt_inv (den_ne z)).comp z (den_hasFDerivAt z)).congr_fderiv
  ext v
  change denD z v * (-((den z)^2)⁻¹) = -((den z)^2)⁻¹ * denD z v
  exact mul_comm _ _

private def numD (α : ℂ →L[ℝ] ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (den z)⁻¹ • ((-2 : ℝ) • α) - ((-2 * α z) / (den z)^2) • denD z

private def heightD (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ((-2 : ℝ) / (den z)^2) • denD z

private theorem coord_hasFDerivAt (α : ℂ →L[ℝ] ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (-2 * α w) / den w) (numD α z) z := by
  have h : HasFDerivAt (fun w : ℂ => -2 * α w) ((-2 : ℝ) • α) z :=
    ((-2 : ℝ) • α).hasFDerivAt
  simp only [div_eq_mul_inv]
  apply (h.mul (den_inv_hasFDerivAt z)).congr_fderiv
  ext v
  simp only [numD, add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [den_ne z]
  ring

private theorem height_hasFDerivAt (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (2 - den w) / den w) (heightD z) z := by
  have h := (den_hasFDerivAt z).const_sub (2 : ℝ)
  simp only [div_eq_mul_inv]
  apply (h.mul (den_inv_hasFDerivAt z)).congr_fderiv
  ext v
  simp only [heightD, add_apply, smul_apply, smul_eq_mul, neg_apply]
  field_simp [den_ne z]
  ring

private theorem coord_derivative (L : E →L[ℝ] ℝ) (L' : ℂ →L[ℝ] ℝ)
    (z : ℂ) (hL : HasFDerivAt (fun w : ℂ => L (orientedNorthAmbient w)) L' z) (v : ℂ) :
    L (fderiv ℝ orientedNorthAmbient z v) = L' v := by
  have h := L.hasFDerivAt.comp z
    ((northAmbient_smooth.differentiable (by simp) z).hasFDerivAt)
  have hEq := h.fderiv.symm.trans hL.fderiv
  exact DFunLike.congr_fun hEq v

private theorem realE_D (z v : ℂ) :
    realE (fderiv ℝ orientedNorthAmbient z v) = numD Complex.reCLM z v := by
  apply coord_derivative
  simpa only [realE_graph, Complex.reCLM_apply] using coord_hasFDerivAt Complex.reCLM z

private theorem imagE_D (z v : ℂ) :
    imagE (fderiv ℝ orientedNorthAmbient z v) = numD Complex.imCLM z v := by
  apply coord_derivative
  simpa only [imagE_graph, Complex.imCLM_apply] using coord_hasFDerivAt Complex.imCLM z

private theorem heightE_D (z v : ℂ) :
    heightE (fderiv ℝ orientedNorthAmbient z v) = heightD z v := by
  apply coord_derivative
  simpa only [heightE_graph] using height_hasFDerivAt z

/-- Exact signed area coefficient of the genuine inverse stereographic chart.
This verifies the factor four on every ordered pair, not just the norm
or the absolute value of a Jacobian. -/
theorem orientedNorthAmbient_area (z u v : ℂ) :
    ambientArea (orientedNorthAmbient z)
      ![fderiv ℝ orientedNorthAmbient z u, fderiv ℝ orientedNorthAmbient z v] =
        4 * ((den z)^2)⁻¹ * (u.re * v.im - u.im * v.re) := by
  rw [ambientArea_eval, realE_graph, imagE_graph, heightE_graph]
  simp only [realE_D, imagE_D, heightE_D, numD, heightD, denD, add_apply,
    sub_apply, smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply]
  field_simp [den_ne z]
  unfold den
  ring

#print axioms orientedNorthAmbient_area


/-- Rotation about the real axis by π; it fixes real, reverses imaginary and height. -/
private def rotate : E →L[ℝ] E :=
  prodE.symm.toContinuousLinearMap.comp
    ((Complex.conjCLE.toContinuousLinearMap.prodMap (-ContinuousLinearMap.id ℝ ℝ)).comp
      prodE.toContinuousLinearMap)

private theorem rotate_real (w : E) : realE (rotate w) = realE w := Complex.conj_re _
private theorem rotate_imag (w : E) : imagE (rotate w) = -imagE w := Complex.conj_im _
private theorem rotate_height (w : E) : heightE (rotate w) = -heightE w := rfl

private theorem rotate_area (p u v : E) :
    ambientArea (rotate p) ![rotate u,rotate v] = ambientArea p ![u,v] := by
  simp only [ambientArea_eval, rotate_real, rotate_imag, rotate_height]
  ring

theorem orientedSouthChart_ambient (z : ℂ) :
    (orientedSouthChart z).val = rotate (orientedNorthAmbient z) := by
  rw [← orientedNorthChart_ambient]
  apply prodE.injective
  change -(WithLp.ofLp (southChart z).val) =
    (conj (-(WithLp.ofLp (northChart z).val).1), -(-(WithLp.ofLp (northChart z).val).2))
  rw [northRawFormula, southRawFormula]
  apply Prod.ext
  · change -((2 / (‖z‖^2+1) : ℝ) • conj z) = conj (-((2 / (‖z‖^2+1) : ℝ) • z))
    rw [map_neg]
    exact congrArg Neg.neg ((Complex.conjCLE.toContinuousLinearMap.map_smul _ _).symm)
  · change -(-((‖z‖^2-1)/(‖z‖^2+1))) = _
    rfl

private theorem orientedSouthAmbient_area (z u v : ℂ) :
    let F := fun z : ℂ => rotate (orientedNorthAmbient z)
    ambientArea (F z) ![fderiv ℝ F z u, fderiv ℝ F z v] =
      4 * ((den z)^2)⁻¹ * (u.re * v.im - u.im * v.re) := by
  dsimp
  have h := (rotate.hasFDerivAt.comp z
    ((northAmbient_smooth.differentiable (by simp) z).hasFDerivAt)).fderiv
  change fderiv ℝ (fun z : ℂ => rotate (orientedNorthAmbient z)) z = _ at h
  rw [h]
  change ambientArea (rotate (orientedNorthAmbient z))
    ![rotate (fderiv ℝ orientedNorthAmbient z u), rotate (fderiv ℝ orientedNorthAmbient z v)] = _
  rw [rotate_area]
  exact orientedNorthAmbient_area z u v

private theorem orientedMap_smooth :
    ContMDiff 𝓘(ℝ, X) (𝓡 2) ∞ orientedProjectiveToSphere :=
  contMDiff_neg_sphere.comp projectiveToSphere_smooth

private def chartScalar : X →L[ℝ] ℂ := Ch15Wirtinger.dz (0 : Fin 1)

private theorem chartFrom_eq_scalar (i : Fin 2) (z : X) :
    fromAffine i z = chartFromComplex i (chartScalar z) := by
  change fromAffine i z = fromAffine i (EuclideanSpace.single 0 (z 0))
  congr 1
  ext j
  fin_cases j
  simp

private theorem orientedNorth_fromAffine (z : X) :
    (orientedProjectiveToSphere (fromAffine (0 : Fin 2) z)).val =
      orientedNorthAmbient (chartScalar z) := by
  rw [chartFrom_eq_scalar, orientedProjectiveToSphere, projectiveToSphere_chart0]
  exact orientedNorthChart_ambient _

private theorem orientedSouth_fromAffine (z : X) :
    (orientedProjectiveToSphere (fromAffine (1 : Fin 2) z)).val =
      rotate (orientedNorthAmbient (chartScalar z)) := by
  rw [chartFrom_eq_scalar, orientedProjectiveToSphere, projectiveToSphere_chart1]
  exact orientedSouthChart_ambient _

private theorem affine_memAtlas (i : Fin 2) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem fromAffine_smooth (i : Fin 2) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (affine_memAtlas i))

private theorem fromAffine_chain (i : Fin 2) (z : X) :
    let F : X → SphereAmbient := fun y => (orientedProjectiveToSphere (fromAffine i y)).val
    fderiv ℝ F z =
      (mfderiv (𝓡 2) 𝓘(ℝ, SphereAmbient) (fun s : S => s.val)
        (orientedProjectiveToSphere (fromAffine i z))).comp
      ((mfderiv 𝓘(ℝ, X) (𝓡 2) orientedProjectiveToSphere (fromAffine i z)).comp
        (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) (fromAffine i) z)) := by
  dsimp
  rw [← mfderiv_eq_fderiv]
  have hs : MDifferentiable (𝓡 2) 𝓘(ℝ, SphereAmbient) (fun s : S => s.val) :=
    contMDiff_coe_sphere.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hp := orientedMap_smooth.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hf := (fromAffine_smooth i).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [show (fun y : X => (orientedProjectiveToSphere (fromAffine i y)).val) =
    (fun s : S => s.val) ∘ (orientedProjectiveToSphere ∘ fromAffine i) from rfl]
  rw [mfderiv_comp z (hs _) ((hp _).comp z (hf z)), mfderiv_comp z (hp _) (hf z)]
  rfl

private theorem area_raw_fromAffine (i : Fin 2) (z u v : X) :
    let F : X → SphereAmbient := fun y => (orientedProjectiveToSphere (fromAffine i y)).val
    ambientArea (F z) ![fderiv ℝ F z u, fderiv ℝ F z v] =
      4 * affineDensity z * ((u 0).re * (v 0).im - (u 0).im * (v 0).re) := by
  fin_cases i
  · have h : (fun y : X => (orientedProjectiveToSphere (fromAffine (0 : Fin 2) y)).val) =
      orientedNorthAmbient ∘ chartScalar := funext orientedNorth_fromAffine
    have hD := (((northAmbient_smooth.differentiable (by simp) (chartScalar z)).hasFDerivAt).comp
      z chartScalar.hasFDerivAt).fderiv
    dsimp
    rw [orientedNorth_fromAffine, h, hD]
    exact orientedNorthAmbient_area (chartScalar z) (chartScalar u) (chartScalar v)
  · have h : (fun y : X => (orientedProjectiveToSphere (fromAffine (1 : Fin 2) y)).val) =
      (fun w => rotate (orientedNorthAmbient w)) ∘ chartScalar := funext orientedSouth_fromAffine
    have hs : ContDiff ℝ ∞ (fun w : ℂ => rotate (orientedNorthAmbient w)) :=
      rotate.contDiff.comp northAmbient_smooth
    have hD := (((hs.differentiable (by simp) (chartScalar z)).hasFDerivAt).comp
      z chartScalar.hasFDerivAt).fderiv
    dsimp
    rw [orientedSouth_fromAffine, h, hD]
    exact orientedSouthAmbient_area (chartScalar z) (chartScalar u) (chartScalar v)

#print axioms orientedSouthChart_ambient
#print axioms area_raw_fromAffine


/-- Globally, the oriented map to the unit sphere multiplies the actual
Fubini--Study form by four. Both atlas charts, including their origins,
are covered by the signed identity. -/
theorem outwardArea_pullback_projective :
    Form.pullback orientedProjectiveToSphere outwardArea = (4 : ℝ) • projectiveFSForm := by
  funext p
  ext t
  have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  rw [ht]
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have hz : fromAffine i z = p := fromAffine_affineCoordinates i p hi
  let A : X →L[ℝ] X := mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) (affineCoordinates i) p
  let B : X →L[ℝ] X := mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) (fromAffine i) z
  have he : (affinePartialHomeomorph i).MDifferentiable 𝓘(ℝ, X) 𝓘(ℝ, X) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (affine_memAtlas i)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (affine_memAtlas i)).mdifferentiableOn (by simp)⟩
  have hBA (w : X) : B (A w) = w :=
    DFunLike.congr_fun (he.symm_comp_deriv hi) w
  let D : X →L[ℝ] V := mfderiv 𝓘(ℝ, X) (𝓡 2) orientedProjectiveToSphere p
  let C : V →L[ℝ] SphereAmbient := mfderiv (𝓡 2) 𝓘(ℝ, SphereAmbient)
    (fun s : S => s.val) (orientedProjectiveToSphere p)
  have hArea := area_raw_fromAffine i z (A (t 0)) (A (t 1))
  dsimp only at hArea
  rw [fromAffine_chain, hz] at hArea
  change ambientArea (orientedProjectiveToSphere p).val
    ![C (D (B (A (t 0)))), C (D (B (A (t 1))))] = _ at hArea
  rw [hBA, hBA] at hArea
  have hFS := Ch16ProjectiveKahler.projectiveFSForm_eval_affine i p hi (t 0) (t 1)
  change projectiveFSForm p ![t 0,t 1] =
    localFSRealForm z ![A (t 0), A (t 1)] at hFS
  have hFS' : projectiveFSForm p ![t 0,t 1] =
      affineDensity z * (((A (t 0)) 0).re * ((A (t 1)) 0).im -
        ((A (t 0)) 0).im * ((A (t 1)) 0).re) := by
    rw [hFS]
    rw [localFSRealForm_one, ContinuousAlternatingMap.smul_apply, dxWedgeDy_apply, smul_eq_mul]
  simp only [Form.pullback, outwardArea, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ambientArea (orientedProjectiveToSphere p).val
    (C ∘ (D ∘ ![t 0,t 1])) = 4 * projectiveFSForm p ![t 0,t 1]
  rw [show C ∘ (D ∘ ![t 0,t 1]) = ![C (D (t 0)), C (D (t 1))] by
    funext j; fin_cases j <;> rfl, hArea,hFS']
  ring

/-- Homework 12 item 7, as a global equality of actual differential forms. -/
theorem projectiveFSForm_eq_quarter_outwardArea :
    projectiveFSForm = (1/4 : ℝ) • Form.pullback orientedProjectiveToSphere outwardArea := by
  rw [outwardArea_pullback_projective, smul_smul]
  norm_num

#print axioms outwardArea_pullback_projective
#print axioms projectiveFSForm_eq_quarter_outwardArea


/-- The antipodal correction is an actual real smooth diffeomorphism. -/
def sphereAntipodal : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S where
  toEquiv := Equiv.neg S
  contMDiff_toFun := contMDiff_neg_sphere
  contMDiff_invFun := contMDiff_neg_sphere

/-- Oriented representative of the real projective-line sphere diffeomorphism. -/
def orientedProjectiveSphereDiffeomorph : P ≃ₘ⟮𝓘(ℝ, X), 𝓡 2⟯ S :=
  projectiveSphereDiffeomorph.trans sphereAntipodal

theorem outwardArea_pullback_orientedDiffeomorph :
    Form.pullback orientedProjectiveSphereDiffeomorph outwardArea = (4 : ℝ) • projectiveFSForm :=
  outwardArea_pullback_projective

#print axioms orientedProjectiveSphereDiffeomorph
#print axioms outwardArea_pullback_orientedDiffeomorph

end CannasHarness.Smooth.Ch16CP1SphereArea
