import CannasHarness.HW03ActualNativeCotangentEulerGenerator

/-! Cannas HW3(3): the exact negative-clock compensation of a
genuine Euler-coordinate path has derivative zero, by the real
product rule and the signed exponential derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => Phase E
local notation "D" => Fiber E

def eulerNormalizedModelPath (q : ℝ → P) (t : ℝ) : P :=
  ((q t).1, Real.exp (-t) • (q t).2)

theorem eulerNormalizedModelPath_hasDerivAt_zero {q : ℝ → P} {t : ℝ}
    (hq : HasDerivAt q (0,(q t).2) t) :
    HasDerivAt (eulerNormalizedModelPath q) 0 t := by
  let L : P →L[ℝ] E := ContinuousLinearMap.fst ℝ E D
  let R : P →L[ℝ] D := ContinuousLinearMap.snd ℝ E D
  have hL : HasFDerivAt (⇑L) L (q t) := L.hasFDerivAt
  have hR : HasFDerivAt (⇑R) R (q t) := R.hasFDerivAt
  have h₁ : HasDerivAt (fun s => (q s).1) 0 t := hL.comp_hasDerivAt t hq
  have h₂ : HasDerivAt (fun s => (q s).2) (q t).2 t := by
    change HasDerivAt (R ∘ q) (R (0,(q t).2)) t
    exact hR.comp_hasDerivAt t hq
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have he₀ := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' (𝕜 := ℝ) (x := t))
    change HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t at he₀
    simpa only [mul_neg,mul_one] using he₀
  have hFiber₀ : HasDerivAt (fun s => Real.exp (-s) • (q s).2)
      (Real.exp (-t) • (q t).2 + (-Real.exp (-t)) • (q t).2) t := he.smul h₂
  have hn : (-Real.exp (-t)) • (q t).2 = -(Real.exp (-t) • (q t).2) :=
    neg_smul (Real.exp (-t)) (q t).2
  have hFiber : HasDerivAt (fun s => Real.exp (-s) • (q s).2) 0 t :=
    hFiber₀.congr_deriv (by rw [hn,add_neg_cancel])
  exact h₁.prodMk hFiber

#print axioms eulerNormalizedModelPath_hasDerivAt_zero
end CannasHarness.Smooth.HW03ActualCotangentEuler
