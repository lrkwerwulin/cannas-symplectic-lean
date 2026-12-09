import CannasHarness.CodexAIGCChapter27CP2Smooth
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! §27.3 PDF180:b004: actual Fubini–Study Hamiltonian differential
on the normalized CP² affine charts, in ordinary radian angular units. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff ComplexConjugate Matrix
namespace CannasHarness.Smooth.Ch27CP2Moment
open Ch15ProjectiveCharts Ch16LocalFSKahler Ch16LocalFSPositivity Ch16FubiniStudyOverlap
local notation "X" => Ch15Chart 2
local notation "P" => CP 2
local notation "I" => 𝓘(ℝ,X)

def affineAngular (a b : ℝ) (z : X) : X :=
  WithLp.toLp 2 ![Complex.I * a * z 0,Complex.I * b * z 1]

private def reCoord (j : Fin 2) : X →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj j : X →L[ℂ] ℂ).restrictScalars ℝ)
private def imCoord (j : Fin 2) : X →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj j : X →L[ℂ] ℂ).restrictScalars ℝ)
private theorem reCoord_apply (j : Fin 2) (z : X) : reCoord j z = (z j).re := rfl
private theorem imCoord_apply (j : Fin 2) (z : X) : imCoord j z = (z j).im := rfl
private def q (j : Fin 2) (z : X) := (reCoord j z)^2 + (imCoord j z)^2
private def s (j : Fin 2) (z u : X) := reCoord j z * reCoord j u + imCoord j z * imCoord j u

private theorem q_eq_norm (j : Fin 2) (z : X) : q j z = ‖z j‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (z j).re^2 + (z j).im^2 = _
  ring

private theorem den_eq (z : X) : den z = 1 + q 0 z + q 1 z := by
  unfold den
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,q_eq_norm,q_eq_norm]
  ring

private theorem fs_inner_two (v w : X) :
    inner ℂ v w = conj (v 0) * w 0 + conj (v 1) * w 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change w 0 * conj (v 0) + w 1 * conj (v 1) = _
  ring

private theorem angular_coord (a b : ℝ) (z : X) :
    (affineAngular a b z 0 = Complex.I * a * z 0) ∧
    (affineAngular a b z 1 = Complex.I * b * z 1) := ⟨rfl,rfl⟩

theorem affineFS_angular_pair (a b : ℝ) (z u : X) :
    localFSRealForm z ![affineAngular a b z,u] =
      -(a * s 0 z u + b * s 1 z u) / den z +
        (a * q 0 z + b * q 1 z) * (s 0 z u + s 1 z u) / (den z)^2 := by
  change (localFSForm z ![affineAngular a b z,u]).re = _
  rw [localFSForm_pair,Complex.ofReal_re]
  unfold hermitianKernel
  rw [← Complex.ofReal_pow,Complex.sub_im,Complex.div_ofReal_im,Complex.div_ofReal_im,
    fs_inner_two,fs_inner_two,fs_inner_two]
  obtain ⟨h0,h1⟩ := angular_coord a b z
  simp only [h0,h1]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im,Complex.mul_re,
    Complex.add_im,Complex.add_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    q,s,reCoord_apply,imCoord_apply]
  have hd := (den_pos z).ne'
  field_simp [hd]; ring

private def dq (j : Fin 2) (z : X) : X →L[ℝ] ℝ :=
  (2 * reCoord j z) • reCoord j + (2 * imCoord j z) • imCoord j

private theorem q_deriv (j : Fin 2) (z : X) : HasFDerivAt (q j) (dq j z) z := by
  have h := ((reCoord j).hasFDerivAt (x := z)).pow 2 |>.add
    (((imCoord j).hasFDerivAt (x := z)).pow 2)
  have ht (r : ℝ) : (2 : ℕ) • r ^ ((2 : ℕ) - 1) = 2 * r := by norm_num [two_nsmul,two_mul]
  unfold dq
  erw [← ht,← ht]
  exact h

/-- The weighted affine scalar, up to the pivot-dependent constant. -/
def affineHamiltonian (a b : ℝ) (z : X) : ℝ :=
  -(1/2) * ((a*q 0 z + b*q 1 z) / den z)

/-- Radian angular velocity and the −1/2 coefficient are exactly
compatible with the native Fubini–Study normalization. -/
theorem affineHamiltonian_differential (a b : ℝ) (z u : X) :
    fderiv ℝ (affineHamiltonian a b) z u = localFSRealForm z ![affineAngular a b z,u] := by
  let N (x : X) := a*q 0 x + b*q 1 x
  let dN : X →L[ℝ] ℝ := a • dq 0 z + b • dq 1 z
  let dD : X →L[ℝ] ℝ := dq 0 z + dq 1 z
  have hN : HasFDerivAt N dN z := ((q_deriv 0 z).const_mul a).add ((q_deriv 1 z).const_mul b)
  have hD : HasFDerivAt den dD z := by
    have h := ((hasFDerivAt_const (1 : ℝ) z).add (q_deriv 0 z)).add (q_deriv 1 z)
    rw [zero_add] at h
    have he : den (n := 2) = fun x => 1+q 0 x+q 1 x := funext den_eq
    rwa [he]
  have hd := (den_pos z).ne'
  have H := (hN.mul ((hasFDerivAt_inv' (𝕜 := ℝ) hd).comp z hD)).const_mul (-(1/2 : ℝ))
  have he : affineHamiltonian a b = fun x => -(1/2 : ℝ) * (N x * (den x)⁻¹) := by
    funext x
    simp only [affineHamiltonian,N,div_eq_mul_inv]
  rw [he]
  change (fderiv ℝ (fun y => -(1/2 : ℝ) * (N * ((Inv.inv : ℝ → ℝ) ∘ (den (n := 2)))) y) z) u = _
  rw [H.fderiv,affineFS_angular_pair]
  simp only [dN,dD,N,dq,s,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,Function.comp_apply,smul_eq_mul]
  field_simp [hd]; ring


/-- Angular frequencies of the three marked homogeneous coordinates, in radians. -/
def phaseFrequency (r : ℝ × ℝ) : Fin 3 → ℝ := ![0,r.1,r.2]

def pivotAngular (r : ℝ × ℝ) (i : Fin 3) (z : X) : X :=
  affineAngular (phaseFrequency r (i.succAbove 0) - phaseFrequency r i)
    (phaseFrequency r (i.succAbove 1) - phaseFrequency r i) z

/-- Pair the two printed coordinates with a radian angular direction. -/
def weightedMoment (r : ℝ × ℝ) (p : P) :=
  r.1 * (momentCoordinates p).1 + r.2 * (momentCoordinates p).2

theorem weightedMoment_fromAffine (r : ℝ × ℝ) (i : Fin 3) (z : X) :
    weightedMoment r (fromAffine i z) =
      -(1/2 : ℝ) * phaseFrequency r i +
        affineHamiltonian (phaseFrequency r (i.succAbove 0) - phaseFrequency r i)
          (phaseFrequency r (i.succAbove 1) - phaseFrequency r i) z := by
  let v := homogeneousRepresentative i z
  let a (j : Fin 3) := phaseFrequency r j
  have hd : ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 = den z := by
    have h : (∑ j : Fin 3, ‖v j‖^2) = 1 + (q 0 z + q 1 z) := by
      rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_two]
      simp only [v,homogeneousRepresentative_pivot, homogeneousRepresentative_succAbove,
        norm_one, one_pow,q_eq_norm]
    rw [Fin.sum_univ_succ,Fin.sum_univ_two] at h
    change ‖v 0‖^2 + (‖v 1‖^2 + ‖v 2‖^2) = _ at h
    rw [den_eq]
    linarith only [h]
  have hn : r.1 * ‖v 1‖^2 + r.2 * ‖v 2‖^2 =
      a i + a (i.succAbove 0) * q 0 z + a (i.succAbove 1) * q 1 z := by
    have h : (∑ j : Fin 3, a j * ‖v j‖^2) =
        a i + (a (i.succAbove 0) * q 0 z + a (i.succAbove 1) * q 1 z) := by
      rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_two]
      simp only [v,homogeneousRepresentative_pivot, homogeneousRepresentative_succAbove,
        norm_one,one_pow,mul_one,q_eq_norm]
    rw [Fin.sum_univ_succ,Fin.sum_univ_two] at h
    change 0 * ‖v 0‖^2 + (r.1 * ‖v 1‖^2 + r.2 * ‖v 2‖^2) = _ at h
    rw [zero_mul,zero_add,← add_assoc] at h
    exact h
  unfold weightedMoment
  rw [momentCoordinates_fromAffine]
  change r.1 * (-(1/2 : ℝ) * (‖v 1‖^2 / (‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2))) +
    r.2 * (-(1/2 : ℝ) * (‖v 2‖^2 / (‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2))) = _
  rw [hd]
  have he :
      r.1 * (-(1/2 : ℝ) * (‖v 1‖^2 / den z)) +
        r.2 * (-(1/2 : ℝ) * (‖v 2‖^2 / den z)) =
        -(1/2 : ℝ) * ((r.1 * ‖v 1‖^2 + r.2 * ‖v 2‖^2) / den z) := by ring
  rw [he,hn]
  change -(1/2 : ℝ) * ((a i + a (i.succAbove 0) * q 0 z + a (i.succAbove 1) * q 1 z) / den z) =
    -(1/2 : ℝ) * a i +
      affineHamiltonian (a (i.succAbove 0) - a i) (a (i.succAbove 1) - a i) z
  unfold affineHamiltonian
  have hne := (den_pos z).ne'
  field_simp [hne]
  rw [den_eq]
  ring

theorem weightedMoment_affine_differential (r : ℝ × ℝ) (i : Fin 3) (z u : X) :
    fderiv ℝ (weightedMoment r ∘ fromAffine i) z u = localFSRealForm z ![pivotAngular r i z,u] := by
  have h : weightedMoment r ∘ fromAffine i =
      fun y : X => -(1/2 : ℝ) * phaseFrequency r i +
        affineHamiltonian (phaseFrequency r (i.succAbove 0) - phaseFrequency r i)
          (phaseFrequency r (i.succAbove 1) - phaseFrequency r i) y :=
    funext (weightedMoment_fromAffine r i)
  rw [h,fderiv_const_add]
  exact affineHamiltonian_differential _ _ _ _


/-- A literal torus one-parameter subgroup, with radian speeds. -/
def angularTorusCurve (r : ℝ × ℝ) (t : ℝ) : PhaseTorus :=
  (Circle.exp (t*r.1),Circle.exp (t*r.2))

private theorem curve_phase (r : ℝ × ℝ) (t : ℝ) (i : Fin 3) :
    phase (angularTorusCurve r t) i = Circle.exp (t * phaseFrequency r i) := by
  fin_cases i
  · change 1 = Circle.exp (t * 0)
    simp
  · rfl
  · rfl

theorem angularTorusCurve_affine_coordinate (r : ℝ × ℝ) (i : Fin 3) (j : Fin 2)
    (z : X) (t : ℝ) :
    affineRotate i (angularTorusCurve r t) z j =
      (Circle.exp (t * (phaseFrequency r (i.succAbove j) - phaseFrequency r i)) : ℂ) * z j := by
  change (((phase (angularTorusCurve r t) (i.succAbove j) : ℂ) /
    (phase (angularTorusCurve r t) i : ℂ)) * z j) = _
  rw [curve_phase,curve_phase,mul_sub,Circle.exp_sub,Circle.coe_div]

private theorem complex_circle_zero_derivative :
    HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
  simp only [Circle.coe_exp]
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const Complex.I)
  have h := (((Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ)
    ).comp_hasDerivAt 0 hi
  simpa [ContinuousLinearMap.toSpanSingleton_apply, Function.comp_def] using h

/-- The explicit pivot angular vector is the real derivative of the actual
affine rotation at time zero, not a separately stipulated generator. -/
theorem angularTorusCurve_affine_hasDerivAt (r : ℝ × ℝ) (i : Fin 3) (z : X) :
    HasDerivAt (fun t : ℝ => affineRotate i (angularTorusCurve r t) z) (pivotAngular r i z) 0 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm
  let f (t : ℝ) (j : Fin 2) := affineRotate i (angularTorusCurve r t) z j
  let v (j : Fin 2) := pivotAngular r i z j
  have hf (j : Fin 2) : HasDerivAt (fun t => f t j) (v j) 0 := by
    let c := phaseFrequency r (i.succAbove j) - phaseFrequency r i
    have hc : HasDerivAt (fun t : ℝ => t*c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    have h0 : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I (0*c) := by
      rw [zero_mul]; exact complex_circle_zero_derivative
    have H := h0.scomp 0 hc
    have HH := (show HasDerivAt (fun t : ℝ => (Circle.exp (t*c) : ℂ)) (c • Complex.I) 0 by
      simpa [Function.comp_def] using H).mul_const (z j)
    have he : (fun t => f t j) = fun t => (Circle.exp (t*c) : ℂ) * z j :=
      funext (angularTorusCurve_affine_coordinate r i j z)
    rw [he]
    have hv : v j = (c • Complex.I) * z j := by
      rw [Complex.real_smul]
      fin_cases j
      · change Complex.I * (c : ℂ) * z 0 = _
        rw [mul_comm Complex.I (c : ℂ)]
        rfl
      · change Complex.I * (c : ℂ) * z 1 = _
        rw [mul_comm Complex.I (c : ℂ)]
        rfl
    rwa [hv]
  have hp : HasDerivAt f v 0 := hasDerivAt_pi.mpr hf
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp


open Ch16ProjectiveFSDescent

/-- The actual time-zero velocity on native CP² of the radian torus path. -/
def orbitAngularVelocity (r : ℝ × ℝ) (p : P) : TangentSpace I p :=
  mfderiv 𝓘(ℝ,ℝ) I (fun t => rotate (angularTorusCurve r t) p) 0 (1 : ℝ)

set_option backward.isDefEq.respectTransparency false in
theorem orbitAngularVelocity_fromAffine (r : ℝ × ℝ) (i : Fin 3) (z : X) :
    orbitAngularVelocity r (fromAffine i z) =
      mfderiv I I (fromAffine i) z (pivotAngular r i z) := by
  let L (t : ℝ) := affineRotate i (angularTorusCurve r t) z
  have hL := angularTorusCurve_affine_hasDerivAt r i z
  have h0 : L 0 = z := by
    ext j
    change affineRotate i (angularTorusCurve r 0) z j = z j
    rw [angularTorusCurve_affine_coordinate,zero_mul,Circle.exp_zero,Circle.coe_one,one_mul]
  have hAtlas : affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hb : ContMDiff I I ∞ (fromAffine i) :=
    contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas hAtlas)
  have hc : (fun t => rotate (angularTorusCurve r t) (fromAffine i z)) = fromAffine i ∘ L :=
    funext fun t => rotate_fromAffine i (angularTorusCurve r t) z
  have hd := mfderiv_comp (0 : ℝ) (hb.mdifferentiableAt (x := L 0) (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hL.differentiableAt)
  rw [h0,mfderiv_eq_fderiv] at hd
  change (mfderiv 𝓘(ℝ,ℝ) I (fromAffine i ∘ L) 0 : ℝ →L[ℝ] X) =
    (mfderiv I I (fromAffine i) z).comp (fderiv ℝ L 0) at hd
  have h₁ : fderiv ℝ L 0 (1 : ℝ) = pivotAngular r i z := by
    rw [hL.hasFDerivAt.fderiv]
    simp
  have he := DFunLike.congr_fun hd (1 : ℝ)
  change mfderiv 𝓘(ℝ,ℝ) I (fromAffine i ∘ L) 0 (1 : ℝ) =
    mfderiv I I (fromAffine i) z (fderiv ℝ L 0 1) at he
  rw [h₁] at he
  unfold orbitAngularVelocity
  rw [hc]
  exact he

/-- With the printed normalization −1/2 and no 2π factor in the radian
angular parameter, the derivative is the intrinsic contraction of the
actual global Fubini–Study form with the actual orbit velocity. -/
theorem weightedMoment_intrinsic_orbitDifferential (r : ℝ × ℝ) (p : P)
    (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ,ℝ) (weightedMoment r) p v =
      Form.eval₂ projectiveFSForm p (orbitAngularVelocity r p) v := by
  have hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ (weightedMoment r) := by
    have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => r.1*x.1+r.2*x.2) :=
      (contDiff_const.mul (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst ℝ ℝ))).add
        (contDiff_const.mul (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd ℝ ℝ)))
    exact h.contMDiff.comp momentCoordinates_contMDiff
  have step (i : Fin 3) (z : X) (u : TangentSpace I (fromAffine i z)) :
      mfderiv I 𝓘(ℝ,ℝ) (weightedMoment r) (fromAffine i z) u =
        Form.eval₂ projectiveFSForm (fromAffine i z)
          (orbitAngularVelocity r (fromAffine i z)) u := by
    rw [orbitAngularVelocity_fromAffine]
    exact (cp2FS_momentChart_iff i z (pivotAngular r i z) _ hf).mpr
      (weightedMoment_affine_differential r i z) u
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have h : fromAffine i z = p := fromAffine_affineCoordinates i p hi
  exact (h ▸ step i z) v

#print axioms affineFS_angular_pair
#print axioms affineHamiltonian_differential
#print axioms weightedMoment_fromAffine
#print axioms weightedMoment_affine_differential
#print axioms angularTorusCurve_affine_hasDerivAt
#print axioms orbitAngularVelocity_fromAffine
#print axioms weightedMoment_intrinsic_orbitDifferential
end CannasHarness.Smooth.Ch27CP2Moment
