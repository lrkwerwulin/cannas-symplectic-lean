import CannasHarness.Chapter19ActualWirtingerRiccatiIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.DenselyOrdered

/-! Original §19.5 sharp real Dirichlet Wirtinger inequality.
Use regular subcritical positive cosine ground states and a closed bound
at the actual sharp coefficient; no singular endpoint formula is applied. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval Topology

namespace CannasHarness.Variation.SharpWirtinger

def ch19GroundArg (a b κ t : ℝ) : ℝ := κ*(t-(a+b)/2)
def ch19GroundLogDerivative (a b κ t : ℝ) : ℝ := -κ*Real.tan (ch19GroundArg a b κ t)

theorem ch19_subcritical_ground_argument {a b κ t : ℝ} (hab : a < b)
    (hκ : κ ∈ Ioo 0 (Real.pi/(b-a))) (ht : t ∈ Icc a b) :
    ch19GroundArg a b κ t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have hL : 0 < b-a := sub_pos.mpr hab
  have hκL : κ*(b-a) < Real.pi := (lt_div_iff₀ hL).mp hκ.2
  have h₁ : -(b-a)/2 ≤ t-(a+b)/2 := by linarith [ht.1]
  have h₂ : t-(a+b)/2 ≤ (b-a)/2 := by linarith [ht.2]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hκ.1.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hκ.1.le
  constructor <;> dsimp [ch19GroundArg] <;> nlinarith

theorem ch19_actual_ground_log_derivative {a b κ t : ℝ} (hab : a < b)
    (hκ : κ ∈ Ioo 0 (Real.pi/(b-a))) (ht : t ∈ Icc a b) :
    HasDerivAt (ch19GroundLogDerivative a b κ)
      (-(κ^2)-(ch19GroundLogDerivative a b κ t)^2) t := by
  let x := ch19GroundArg a b κ t
  have hco : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (ch19_subcritical_ground_argument hab hκ ht)
  have harg : HasDerivAt (ch19GroundArg a b κ) κ t := by
    have h := ((hasDerivAt_id t).sub_const ((a+b)/2)).const_mul κ
    simp only [id_eq,mul_one] at h
    change HasDerivAt (ch19GroundArg a b κ) κ t at h
    exact h
  have hT := ((Real.hasDerivAt_tan hco.ne').comp t harg).const_mul (-κ)
  have hTrig : 1 / (Real.cos x)^2 = 1+(Real.tan x)^2 := by
    rw [Real.tan_eq_sin_div_cos,div_pow]
    field_simp [hco.ne']
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hval :
      -κ*(1 / (Real.cos x)^2 * κ) = -(κ^2)-(ch19GroundLogDerivative a b κ t)^2 := by
    rw [hTrig]
    change -κ*((1+(Real.tan x)^2)*κ) = -(κ^2)-(-κ*Real.tan x)^2
    ring
  change HasDerivAt (ch19GroundLogDerivative a b κ) (-κ*(1 / (Real.cos x)^2*κ)) t at hT
  rwa [hval] at hT

/-- The full sharp Dirichlet inequality from the original separate §19.5 exercise,
with actual C¹ and actual within derivatives on the closed interval. -/
theorem ch19_sharp_fixed_endpoint_wirtinger {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    (Real.pi^2/(b-a)^2) * (∫ t in a..b, (f t)^2) ≤
      ∫ t in a..b, (derivWithin f (Icc a b) t)^2 := by
  let c := Real.pi/(b-a)
  let mass := ∫ t in a..b, (f t)^2
  let energy := ∫ t in a..b, (derivWithin f (Icc a b) t)^2
  let S := {κ : ℝ | κ^2 * mass ≤ energy}
  have hc : 0 < c := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hS : IsClosed S :=
    isClosed_le ((continuous_id.pow 2).mul continuous_const) continuous_const
  have hsub : Ioo 0 c ⊆ S := by
    intro κ hκ
    exact ch19_integral_lower_from_riccati hab hf ha hb
      (fun t ht => ch19_actual_ground_log_derivative hab hκ ht)
  have hclose : closure (Ioo 0 c) ⊆ S := hS.closure_subset_iff.mpr hsub
  have hmem : c ∈ closure (Ioo 0 c) := by
    rw [closure_Ioo hc.ne]
    exact ⟨hc.le,le_rfl⟩
  have hcIn := hclose hmem
  change c^2 * mass ≤ energy at hcIn
  simpa only [c,div_pow,mass,energy] using hcIn

#print axioms ch19_actual_ground_log_derivative
#print axioms ch19_sharp_fixed_endpoint_wirtinger
end CannasHarness.Variation.SharpWirtinger
