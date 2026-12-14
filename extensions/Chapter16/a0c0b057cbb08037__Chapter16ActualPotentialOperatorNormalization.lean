import CannasHarness.Chapter17ActualKahlerWirtingerDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Literal potential operators on the actual real tangent model.
Both sides are computed from the Fréchet derivative; their signs and
normalizations are established through the symmetric true Hessian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1450000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology ComplexConjugate

namespace CannasHarness.Ch16ActualPotential
open Ch17KahlerSeparate Ch17ActualKahlerChart Ch17ActualKahlerProduct
variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "J" => modelJ V
local notation "Dual" => V →L[ℝ] ℝ

def potentialSignedDCTake : Dual →L[ℝ] Dual :=
  -((ContinuousLinearMap.compL ℝ V V ℝ).flip J)

def potentialTrueDC (f : V → ℝ) (x : V) : Dual :=
  potentialSignedDCTake (fderiv ℝ f x)

theorem potentialTrueDC_value (f : V → ℝ) (x u : V) :
    potentialTrueDC f x u = -fderiv ℝ f x (J u) := rfl

theorem potentialTrueDC_smooth {U : Set V} {f : V → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (potentialTrueDC f) U :=
  (potentialSignedDCTake (n:=n)).contDiff.comp_contDiffOn
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2

theorem potential_true_Hessian_symmetric {U : Set V} {f : V → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : V} (hx : x ∈ U) (u v : V) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hle : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact ((hf x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt hle u v

theorem potentialTrueDC_derivative {U : Set V} {f : V → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : V} (hx : x ∈ U) (u v : V) :
    fderiv ℝ (potentialTrueDC f) x u v = -fderiv ℝ (fderiv ℝ f) x u (J v) := by
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2 x hx
  have hd := (hD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := (potentialSignedDCTake (n:=n)).hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (potentialTrueDC f)
    (potentialSignedDCTake.comp (fderiv ℝ (fderiv ℝ f) x)) x at h
  rw [h.fderiv]
  rfl

/-- The genuine continuous bilinear chart tensor of one fourth of d dᶜf. -/
def potentialTrueRealTwoForm (f : V → ℝ) (x : V) : RealPairing V :=
  let D := fderiv ℝ (potentialTrueDC f) x
  (1/4 : ℝ) • (D - D.flip)

theorem potentialTrueRealTwoForm_value (f : V → ℝ) (x u v : V) :
    potentialTrueRealTwoForm f x u v =
      (1/4 : ℝ) * (fderiv ℝ (potentialTrueDC f) x u v - fderiv ℝ (potentialTrueDC f) x v u) := rfl

theorem potentialTrueRealTwoForm_skew (f : V → ℝ) (x u v : V) :
    potentialTrueRealTwoForm f x u v = -potentialTrueRealTwoForm f x v u := by
  simp only [potentialTrueRealTwoForm_value]
  ring

def potentialTrueDbarValue (f : V → ℝ) (v x : V) : ℂ :=
  kahlerDbarPart (Complex.ofRealCLM.comp (fderiv ℝ f x)) v

theorem potentialTrueDbarValue_eval (f : V → ℝ) (v x : V) :
    potentialTrueDbarValue f v x =
      (1/2 : ℂ) * ((fderiv ℝ f x v : ℂ) + Complex.I * (fderiv ℝ f x (J v) : ℂ)) := rfl

theorem potentialTrueDbar_derivative
    {U : Set V} {f : V → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (u v : V) :
    fderiv ℝ (potentialTrueDbarValue f v) x u =
      (1/2 : ℂ) * ((fderiv ℝ (fderiv ℝ f) x u v : ℂ) +
        Complex.I * (fderiv ℝ (fderiv ℝ f) x u (J v) : ℂ)) := by
  let d2 := fderiv ℝ (fderiv ℝ f) x
  let P (w : V) : Dual →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ w)
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2 x hx
  have hd := (hD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hE (w : V) : HasFDerivAt (fun y => (fderiv ℝ f y w : ℂ)) ((P w).comp d2) x :=
    (P w).hasFDerivAt.comp x hd.hasFDerivAt
  have h := ((hE v).add ((hE (J v)).const_mul Complex.I)).const_mul (1/2 : ℂ)
  have he : (fun y => (1/2 : ℂ) *
      ((fderiv ℝ f y v : ℂ) + Complex.I * (fderiv ℝ f y (J v) : ℂ))) =
        potentialTrueDbarValue f v :=
    funext (fun y => (potentialTrueDbarValue_eval f v y).symm)
  change HasFDerivAt (fun y => (1/2 : ℂ) *
      ((fderiv ℝ f y v : ℂ) + Complex.I * (fderiv ℝ f y (J v) : ℂ))) _ x at h
  rw [he] at h
  rw [h.fderiv]
  rfl

/-- The (1,1) component of the derivative of the actual dbar one-form,
read on arbitrary real tangent arguments after complexification. -/
def potentialTruePartialDbarValue (f : V → ℝ) (x u v : V) : ℂ :=
  kahlerDzPart (fderiv ℝ (potentialTrueDbarValue f v) x) u -
  kahlerDzPart (fderiv ℝ (potentialTrueDbarValue f u) x) v

theorem potentialTruePartialDbar_normalization
    {U : Set V} {f : V → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (u v : V) :
    (Complex.I/2) * potentialTruePartialDbarValue f x u v =
      (potentialTrueRealTwoForm f x u v : ℂ) := by
  simp only [potentialTruePartialDbarValue,kahlerDzPart_value,
    potentialTrueDbar_derivative hU hf hx,potentialTrueRealTwoForm_value,
    potentialTrueDC_derivative hU hf hx,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  let H := fderiv ℝ (fderiv ℝ f) x
  have hs : ∀ a b, H a b = H b a := potential_true_Hessian_symmetric hU hf hx
  set A : ℂ := (H u (J v) : ℂ)
  set B : ℂ := (H v (J u) : ℂ)
  change (Complex.I/2) * ((1/2) * ((1/2) * ((H u v : ℂ) + Complex.I * A) -
      Complex.I * ((1/2) * ((H (J u) v : ℂ) + Complex.I * (H (J u) (J v) : ℂ)))) -
    (1/2) * ((1/2) * ((H v u : ℂ) + Complex.I * B) -
      Complex.I * ((1/2) * ((H (J v) u : ℂ) + Complex.I * (H (J v) (J u) : ℂ))))) =
      (1/4) * (-A - -B)
  rw [hs v u,hs (J v) (J u),hs (J u) v,hs (J v) u]
  calc
    _ = (1/4) * (-A - -B) + (Complex.I * Complex.I + 1) * (A - B) / 4 := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

#print axioms potentialTrueDC_value
#print axioms potentialTrueDC_smooth
#print axioms potential_true_Hessian_symmetric
#print axioms potentialTrueDC_derivative
#print axioms potentialTrueRealTwoForm_value
#print axioms potentialTrueRealTwoForm_skew
#print axioms potentialTrueDbarValue_eval
#print axioms potentialTrueDbar_derivative
#print axioms potentialTruePartialDbar_normalization

end CannasHarness.Ch16ActualPotential
