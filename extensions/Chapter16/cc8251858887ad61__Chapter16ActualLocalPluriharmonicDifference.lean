import CannasHarness.Chapter16ActualPotentialDifference
import CannasHarness.Chapter11ActualPunctureRadialPotentialExists
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! For the actual real local potential difference, the closed
dᶜ condition is exactly the real-part condition from a genuine
holomorphic function. The imaginary part is the verified radial
primitive, with zero chosen value at the star center. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1950000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Ch16ActualPotential
open Ch17KahlerSeparate Ch17ActualKahlerChart Ch17ActualKahlerProduct
open Smooth.Ch11ActualRadialMesh
variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

def potentialComplexLift (D : V →L[ℝ] ℂ) (h : ∀ u, D (J u) = Complex.I * D u) :
    V →L[ℂ] ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' c u := by
    change D (c • u) = c * D u
    rw [kahler_eigen_direction_scalar D Complex.I h,Complex.re_add_im]
  cont := D.continuous

theorem potentialComplexLift_restrict (D : V →L[ℝ] ℂ)
    (h : ∀ u, D (J u) = Complex.I * D u) :
    (potentialComplexLift D h).restrictScalars ℝ = D :=
  ContinuousLinearMap.ext (fun _ => rfl)

def potentialTrueHolomorphicWitness (f : V → ℝ) (a : V) (x : V) : ℂ :=
  let g := actualLimitRadialPotential (potentialTrueDC f) a
  (f x : ℂ) + Complex.I * ((g x - g a : ℝ) : ℂ)

theorem potentialTrueHolomorphicWitness_real (f : V → ℝ) (a x : V) :
    (potentialTrueHolomorphicWitness f a x).re = f x := by
  simp [potentialTrueHolomorphicWitness,Complex.mul_re]

theorem potentialTrueHolomorphicWitness_imag_center (f : V → ℝ) (a : V) :
    (potentialTrueHolomorphicWitness f a a).im = 0 := by
  simp [potentialTrueHolomorphicWitness]

theorem potentialTrueHolomorphicWitness_differentiableOn
    {U : Set V} {a : V} {f : V → ℝ} (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ ∞ f U) (hc : potentialTrueDCClosed f U) :
    DifferentiableOn ℂ (potentialTrueHolomorphicWitness f a) U := by
  obtain ⟨_,hg⟩ :=
    actual_limit_radial_potential_is_smooth_and_primitive hU hstar
      (potentialTrueDC_smooth hU hf) hc
  intro x hx
  let g := actualLimitRadialPotential (potentialTrueDC f) a
  let R : V →L[ℝ] ℝ := fderiv ℝ f x
  let S : V →L[ℝ] ℝ := potentialTrueDC f x
  let D : V →L[ℝ] ℂ := Complex.ofRealCLM.comp R + Complex.I • Complex.ofRealCLM.comp S
  have hp : HasFDerivAt f R x := ((hf x hx).contDiffAt (hU.mem_nhds hx))
    |>.differentiableAt (by simp) |>.hasFDerivAt
  have hr : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM.comp R) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hp
  have hi : HasFDerivAt (fun z => ((g z - g a : ℝ) : ℂ)) (Complex.ofRealCLM.comp S) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hg x hx).sub_const (g a))
  have hD : HasFDerivAt (potentialTrueHolomorphicWitness f a) D x :=
    hr.add (hi.const_mul Complex.I)
  have hCR (v : V) : D (J v) = Complex.I * D v := by
    have hSJ : S (J v) = R v := by
      change -(R (J (J v))) = R v
      rw [kahlerLocalJ_sq,R.map_neg,neg_neg]
    change (R (J v) : ℂ) + Complex.I * (S (J v) : ℂ) =
      Complex.I * ((R v : ℂ) + Complex.I * (S v : ℂ))
    rw [hSJ,show S v = -R (J v) from rfl,Complex.ofReal_neg]
    calc
      _ = Complex.I * ((R v : ℂ) + Complex.I * -(R (J v) : ℂ)) +
          (Complex.I * Complex.I + 1) * (R (J v) : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  exact (hasFDerivAt_of_restrictScalars ℝ hD
    (potentialComplexLift_restrict D hCR)).differentiableAt.differentiableWithinAt

theorem potentialTrueDC_of_holomorphic_realPart
    {U : Set V} (hU : IsOpen U) {F : V → ℂ} (hF : DifferentiableOn ℂ F U)
    {f : V → ℝ} (hre : ∀ x ∈ U, (F x).re = f x) {x : V} (hx : x ∈ U) :
    HasFDerivAt (fun y => (F y).im) (potentialTrueDC f x) x := by
  let D := fderiv ℂ F x
  let R := D.restrictScalars ℝ
  have hf : HasFDerivAt F R x := ((hF x hx).differentiableAt (hU.mem_nhds hx))
    |>.hasFDerivAt |>.restrictScalars ℝ
  have hr : HasFDerivAt (fun y => (F y).re) (Complex.reCLM.comp R) x :=
    Complex.reCLM.hasFDerivAt.comp x hf
  have hi : HasFDerivAt (fun y => (F y).im) (Complex.imCLM.comp R) x :=
    Complex.imCLM.hasFDerivAt.comp x hf
  have he : (fun y => (F y).re) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => hre y hy)
  have hd : fderiv ℝ f x = Complex.reCLM.comp R := (he.hasFDerivAt_iff.mp hr).fderiv
  have hC : potentialTrueDC f x = Complex.imCLM.comp R := by
    apply ContinuousLinearMap.ext
    intro v
    rw [potentialTrueDC_value,hd]
    change -(D (Complex.I • v)).re = (D v).im
    rw [map_smul]
    simp
  rwa [hC]

theorem potentialTrueDCClosed_of_holomorphic_realPart
    {U : Set V} (hU : IsOpen U) {F : V → ℂ} (hF : DifferentiableOn ℂ F U)
    {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hre : ∀ x ∈ U, (F x).re = f x) :
    potentialTrueDCClosed f U := by
  let g : V → ℝ := fun x => (F x).im
  have hD (x : V) (hx : x ∈ U) : HasFDerivAt g (potentialTrueDC f x) x :=
    potentialTrueDC_of_holomorphic_realPart hU hF hre hx
  have hs : ContDiffOn ℝ ∞ g U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
      ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,
        (potentialTrueDC_smooth hU hf).congr (fun x hx => (hD x hx).fderiv)⟩
  intro x hx u v
  have he : fderiv ℝ g =ᶠ[𝓝 x] potentialTrueDC f :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => (hD y hy).fderiv)
  rw [← he.fderiv_eq]
  exact potential_true_Hessian_symmetric hU hs hx u v

theorem potentialTrueSameForms_iff_holomorphic_difference
    {U : Set V} {a : V} {f g : V → ℝ}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    (∀ x ∈ U, potentialTrueRealTwoForm f x = potentialTrueRealTwoForm g x) ↔
      ∃ F : V → ℂ, DifferentiableOn ℂ F U ∧ (∀ x ∈ U, (F x).re = f x-g x) ∧ (F a).im = 0 := by
  rw [potentialTrueRealTwoForm_eq_iff_difference_closed hU hf hg]
  have hs : ContDiffOn ℝ ∞ (f-g) U := hf.sub hg
  constructor
  · intro h
    exact ⟨potentialTrueHolomorphicWitness (f-g) a,
      potentialTrueHolomorphicWitness_differentiableOn hU hstar hs h,
      fun x _ => potentialTrueHolomorphicWitness_real (f-g) a x,
      potentialTrueHolomorphicWitness_imag_center (f-g) a⟩
  · rintro ⟨F,hF,hRe,_⟩
    exact potentialTrueDCClosed_of_holomorphic_realPart hU hF hs hRe

#print axioms potentialComplexLift_restrict
#print axioms potentialTrueHolomorphicWitness_real
#print axioms potentialTrueHolomorphicWitness_imag_center
#print axioms potentialTrueHolomorphicWitness_differentiableOn
#print axioms potentialTrueDC_of_holomorphic_realPart
#print axioms potentialTrueDCClosed_of_holomorphic_realPart
#print axioms potentialTrueSameForms_iff_holomorphic_difference

end CannasHarness.Ch16ActualPotential
