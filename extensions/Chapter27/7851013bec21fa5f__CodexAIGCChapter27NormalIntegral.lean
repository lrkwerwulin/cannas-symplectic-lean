import CannasHarness.CodexAIGCChapter27FlatNormalRays
import Mathlib.Analysis.Calculus.Taylor

/-! Exact scalar second-order normal Taylor identity, before constructing a smooth coefficient field. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Interval Topology

namespace CannasHarness.Smooth.Ch27NormalIntegral
open Ch27FlatNormalRays
variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem normalRay_taylorIntegral (f : K × N → ℝ) (s : Set (K × N)) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s)
    (hcrit : fderiv ℝ f (b, 0) = 0) :
    f (b, z) - f (b, 0) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, z) (0, z)) := by
  let g := f ∘ normalRay b z
  have hγ : ContDiff ℝ ∞ (normalRay b z) := by
    unfold normalRay
    fun_prop
  have hg (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ ∞ g t :=
    (hf.contDiffAt (hs.mem_nhds (hseg ht))).comp t hγ.contDiffAt
  have h2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr le_top
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr le_top
  have hg2 : ContDiffOn ℝ (2 : ℕ) g (uIcc (0 : ℝ) 1) :=
    fun t ht ↦ ((hg t ht).of_le h2).contDiffWithinAt
  have hUD : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact uniqueDiffOn_Icc zero_lt_one
  have hb : (b, (0 : N)) ∈ s := by
    have hb' := hseg (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    simpa [normalRay] using hb'
  have hFirst : iteratedDerivWithin 1 g (uIcc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD ((hg 0 left_mem_uIcc).of_le h1) left_mem_uIcc,
      iteratedDeriv_one]
    exact normalRay_zero_slope f s hs hf b z hb hcrit
  have hPoly : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = g 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      hFirst, smul_zero, add_zero]
  have hSecond (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      iteratedDerivWithin 2 g (uIcc (0 : ℝ) 1) t =
        fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, z) (0, z) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD ((hg t ht).of_le h2) ht,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (normalRay_second_deriv f s hs hf b z t (hseg ht)).deriv
  have hRem := taylor_integral_remainder (n := 1) (x := (1 : ℝ)) (x₀ := 0) hg2
  rw [hPoly] at hRem
  have hEnd : g 1 - g 0 = f (b, z) - f (b, 0) := by simp [g, normalRay]
  rw [← hEnd, hRem]
  apply intervalIntegral.integral_congr
  intro t ht
  change ((1 - t) ^ 1 / ↑(Nat.factorial 1)) • iteratedDerivWithin 2 g (uIcc 0 1) t =
    (1 - t) * (fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, z) (0, z))
  simp only [hSecond t ht, pow_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul]

end CannasHarness.Smooth.Ch27NormalIntegral
