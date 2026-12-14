import CannasHarness.Chapter29LiteralBookAuthorLevelSphere
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Complex ComplexConjugate ContinuousLinearMap
namespace CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere

/-- The actual diagonal component of the author's moment map. -/
def bookAuthorDiagonalMoment (w : C2) : ℝ :=
  bookAuthorAmbientMoment w 0 + bookAuthorAmbientMoment w 1

def bookAuthorHermitian (w v : C2) : ℂ :=
  conj (w 0) * v 0 + conj (w 1) * v 1

def bookSphereComplexDot (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.reCLM + z.im • Complex.imCLM

theorem bookSphereComplexDot_apply (z v : ℂ) :
    bookSphereComplexDot z v = (conj z * v).re := by
  simp only [bookSphereComplexDot,add_apply,smul_apply,
    smul_eq_mul,Complex.reCLM_apply,Complex.imCLM_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem bookSphere_normSq_hasFDerivAt (z : ℂ) :
    HasFDerivAt Complex.normSq ((2 : ℝ) • bookSphereComplexDot z) z := by
  have hr : HasFDerivAt (fun u : ℂ => u.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun u : ℂ => u.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hfun : (fun u : ℂ => (u.re*u.re) + (u.im*u.im)) = ⇑Complex.normSq := by
    funext u
    exact (Complex.normSq_apply u).symm
  have hmap : z.re • Complex.reCLM + z.re • Complex.reCLM +
      (z.im • Complex.imCLM + z.im • Complex.imCLM) =
      (2 : ℝ) • bookSphereComplexDot z := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [bookSphereComplexDot,add_apply,smul_apply,smul_eq_mul,
      Complex.reCLM_apply,Complex.imCLM_apply]
    ring
  have hh : HasFDerivAt (fun u : ℂ => (u.re*u.re) + (u.im*u.im))
      (z.re • Complex.reCLM + z.re • Complex.reCLM +
        (z.im • Complex.imCLM + z.im • Complex.imCLM)) z := (hr.mul hr).add (hi.mul hi)
  rwa [hfun,hmap] at hh

def bookAuthorSlot (i : Fin 2) : C2 →L[ℝ] ℂ :=
  ContinuousLinearMap.proj i

def bookAuthorDiagonalMomentJet (w : C2) : C2 →L[ℝ] ℝ :=
  (-(2 * Real.pi)) •
    ((bookSphereComplexDot (w 0)).comp (bookAuthorSlot 0) +
      (bookSphereComplexDot (w 1)).comp (bookAuthorSlot 1))

theorem bookAuthorDiagonalMomentJet_apply (w v : C2) :
    bookAuthorDiagonalMomentJet w v = -(2 * Real.pi) * (bookAuthorHermitian w v).re := by
  simp only [bookAuthorDiagonalMomentJet,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,bookSphereComplexDot_apply,bookAuthorSlot,
    ContinuousLinearMap.proj_apply,bookAuthorHermitian,Complex.add_re]

theorem bookAuthorDiagonalMoment_hasFDerivAt (w : C2) :
    HasFDerivAt bookAuthorDiagonalMoment (bookAuthorDiagonalMomentJet w) w := by
  let D0 : C2 →L[ℝ] ℝ :=
    Real.pi • (((2 : ℝ) • bookSphereComplexDot (w 0)).comp (bookAuthorSlot 0))
  let D1 : C2 →L[ℝ] ℝ :=
    Real.pi • (((2 : ℝ) • bookSphereComplexDot (w 1)).comp (bookAuthorSlot 1))
  have h0 : HasFDerivAt (fun p : C2 => Real.pi * Complex.normSq (p 0)) D0 w :=
    ((bookSphere_normSq_hasFDerivAt (w 0)).comp w (bookAuthorSlot 0).hasFDerivAt).const_mul Real.pi
  have h1 : HasFDerivAt (fun p : C2 => Real.pi * Complex.normSq (p 1)) D1 w :=
    ((bookSphere_normSq_hasFDerivAt (w 1)).comp w (bookAuthorSlot 1).hasFDerivAt).const_mul Real.pi
  have hc : HasFDerivAt (fun _ : C2 => (1 : ℝ)) 0 w := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w
  have hd : HasFDerivAt bookAuthorDiagonalMoment ((0-D0)+(0-D1)) w :=
    (hc.sub h0).add (hc.sub h1)
  have he : (0-D0)+(0-D1) = bookAuthorDiagonalMomentJet w := by
    apply ContinuousLinearMap.ext
    intro v
    simp [D0,D1,bookAuthorDiagonalMomentJet]
    ring
  rwa [he] at hd

/-- The actual ambient derivative kernel for the author's zero level.
No manifold structure on the zero subtype is used in this definition. -/
abbrev BookAuthorDiagonalKernel (w : C2) : Submodule ℝ C2 :=
  LinearMap.ker (fderiv ℝ bookAuthorDiagonalMoment w).toLinearMap

theorem bookAuthorDiagonalKernel_iff (w v : C2) :
    v ∈ BookAuthorDiagonalKernel w ↔ (bookAuthorHermitian w v).re = 0 := by
  rw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    (bookAuthorDiagonalMoment_hasFDerivAt w).fderiv,bookAuthorDiagonalMomentJet_apply]
  simp

/-- The literal zero level is regular: its moment derivative sends
the original radial vector w to −4 in the signed convention. -/
theorem bookAuthorDiagonalMoment_radial (w : BookAuthorIntervalLevel) :
    fderiv ℝ bookAuthorDiagonalMoment w.val w.val = -4 := by
  rw [(bookAuthorDiagonalMoment_hasFDerivAt w.val).fderiv,
    bookAuthorDiagonalMomentJet_apply,bookAuthorHermitian,Complex.add_re,
    ← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.ofReal_re]
  calc
    _ = -2 * (Real.pi * (Complex.normSq (w.val 0) + Complex.normSq (w.val 1))) := by ring
    _ = -4 := by rw [bookAuthorLevel_energy]; norm_num

theorem bookAuthorDiagonalMoment_surj_on_level (w : BookAuthorIntervalLevel) :
    Function.Surjective (fderiv ℝ bookAuthorDiagonalMoment w.val) := by
  intro y
  refine ⟨(y/(-4 : ℝ)) • w.val,?_⟩
  rw [map_smul,bookAuthorDiagonalMoment_radial,smul_eq_mul]
  ring

/-- The actual operation read on the north/south quotient chart, in
the corresponding original nonzero slot i. -/
def bookAuthorRatio (i j : Fin 2) (w : C2) : ℂ :=
  w j / w i

def bookAuthorRatioJet (i j : Fin 2) (w : C2) : C2 →L[ℝ] ℂ :=
  ((w i)^2)⁻¹ • ((w i) • bookAuthorSlot j - (w j) • bookAuthorSlot i)

theorem bookAuthorRatioJet_apply (i j : Fin 2) (w v : C2) :
    bookAuthorRatioJet i j w v = (w i * v j - w j * v i) / (w i)^2 := by
  simp only [bookAuthorRatioJet,bookAuthorSlot,smul_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem bookAuthorRatio_hasFDerivAt (i j : Fin 2) (w : C2) (h : w i ≠ 0) :
    HasFDerivAt (bookAuthorRatio i j) (bookAuthorRatioJet i j w) w := by
  let invD : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-((w i)^2)⁻¹)).restrictScalars ℝ
  have hi : HasFDerivAt (fun z : ℂ => z⁻¹) invD (w i) :=
    (hasFDerivAt_inv h).restrictScalars ℝ
  let d : C2 →L[ℝ] ℂ :=
    (w j) • invD.comp (bookAuthorSlot i) + (w i)⁻¹ • bookAuthorSlot j
  have hder : HasFDerivAt (fun q : C2 => q j * (q i)⁻¹) d w :=
    (bookAuthorSlot j).hasFDerivAt.mul (hi.comp w (bookAuthorSlot i).hasFDerivAt)
  have hfun : (fun q : C2 => q j * (q i)⁻¹) = bookAuthorRatio i j :=
    funext (fun q => (div_eq_mul_inv (q j) (q i)).symm)
  have hd : d = bookAuthorRatioJet i j w := by
    apply ContinuousLinearMap.ext
    intro v
    rw [bookAuthorRatioJet_apply]
    change w j * (v i * (-((w i)^2)⁻¹)) + (w i)⁻¹ * v j =
      (w i * v j - w j * v i) / (w i)^2
    field_simp [h]; ring
  rwa [hfun,hd] at hder

#print axioms bookSphere_normSq_hasFDerivAt
#print axioms bookAuthorDiagonalMoment_hasFDerivAt
#print axioms bookAuthorDiagonalKernel_iff
#print axioms bookAuthorDiagonalMoment_radial
#print axioms bookAuthorDiagonalMoment_surj_on_level
#print axioms bookAuthorRatioJet_apply
#print axioms bookAuthorRatio_hasFDerivAt
end CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
