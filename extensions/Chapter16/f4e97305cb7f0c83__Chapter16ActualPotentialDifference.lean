import CannasHarness.Chapter16ActualPotentialOperatorNormalization

/-! Two true local real potentials have identical tensors precisely
when the dᶜ of their actual difference is closed. No replacement of
the derivative by a supplied symmetric form is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1350000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Ch16ActualPotential
open Ch17ActualKahlerChart Ch17ActualKahlerProduct
variable {n : ℕ}
local notation "V" => KahlerCoord n

def potentialTrueDCClosed (f : V → ℝ) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ u v, fderiv ℝ (potentialTrueDC f) x u v =
    fderiv ℝ (potentialTrueDC f) x v u

theorem potentialTrueDC_sub_value
    {U : Set V} {f g : V → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : V} (hx : x ∈ U) :
    potentialTrueDC (f-g) x = potentialTrueDC f x - potentialTrueDC g x := by
  have hdF := ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hdG := ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  change potentialSignedDCTake (fderiv ℝ (f-g) x) =
    potentialSignedDCTake (fderiv ℝ f x) - potentialSignedDCTake (fderiv ℝ g x)
  rw [(hdF.hasFDerivAt.sub hdG.hasFDerivAt).fderiv,map_sub]

theorem potentialTrueRealTwoForm_sub_value
    {U : Set V} {f g : V → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : V} (hx : x ∈ U) :
    potentialTrueRealTwoForm (f-g) x = potentialTrueRealTwoForm f x - potentialTrueRealTwoForm g x := by
  have hF := (((potentialTrueDC_smooth hU hf) x hx).contDiffAt (hU.mem_nhds hx))
    |>.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hG := (((potentialTrueDC_smooth hU hg) x hx).contDiffAt (hU.mem_nhds hx))
    |>.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have he : potentialTrueDC (f-g) =ᶠ[𝓝 x] (potentialTrueDC f - potentialTrueDC g) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => potentialTrueDC_sub_value hU hf hg hy)
  have hder : fderiv ℝ (potentialTrueDC (f-g)) x =
      fderiv ℝ (potentialTrueDC f) x - fderiv ℝ (potentialTrueDC g) x :=
    he.fderiv_eq.trans ((hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply,potentialTrueRealTwoForm_value,hder]
  ring

theorem potentialTrueRealTwoForm_zero_iff (f : V → ℝ) (x : V) :
    potentialTrueRealTwoForm f x = 0 ↔
      ∀ u v, fderiv ℝ (potentialTrueDC f) x u v = fderiv ℝ (potentialTrueDC f) x v u := by
  constructor
  · intro hf u v
    have h := congrArg (fun A : RealPairing V => A u v) hf
    change potentialTrueRealTwoForm f x u v = 0 at h
    rw [potentialTrueRealTwoForm_value,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (by norm_num))
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change potentialTrueRealTwoForm f x u v = 0
    rw [potentialTrueRealTwoForm_value,h u v,sub_self,mul_zero]

theorem potentialTrueRealTwoForm_eq_iff_difference_closed
    {U : Set V} {f g : V → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    (∀ x ∈ U, potentialTrueRealTwoForm f x = potentialTrueRealTwoForm g x) ↔
      potentialTrueDCClosed (f-g) U := by
  constructor
  · intro h x hx
    have he := potentialTrueRealTwoForm_sub_value hU hf hg hx
    have hz : potentialTrueRealTwoForm (f-g) x = 0 := he.trans <| by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      change potentialTrueRealTwoForm f x u v - potentialTrueRealTwoForm g x u v = 0
      rw [h x hx,sub_self]
    exact (potentialTrueRealTwoForm_zero_iff (f-g) x).mp hz
  · intro h x hx
    have he := potentialTrueRealTwoForm_sub_value hU hf hg hx
    rw [(potentialTrueRealTwoForm_zero_iff (f-g) x).mpr (h x hx)] at he
    exact sub_eq_zero.mp he.symm

#print axioms potentialTrueDC_sub_value
#print axioms potentialTrueRealTwoForm_sub_value
#print axioms potentialTrueRealTwoForm_zero_iff
#print axioms potentialTrueRealTwoForm_eq_iff_difference_closed

end CannasHarness.Ch16ActualPotential
