import CannasHarness.Chapter07ActualBorelSmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Exact Taylor coefficients of the actual smooth time-localized
Borel summands. No presumed symbolic evaluation of an iterated derivative
and no assumed convergence of a formal series enter these identities. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualBorelPolynomialJets
open Chapter07ActualBorelTailControl Chapter07ActualBorelSmoothSeries
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E

def borelTimeBump : ContDiffBump (0:ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

def borelPolynomialPiece (a : ℕ→E→V) (n : ℕ) : P→V :=
  fun z=>((borelTimeBump z.1*z.1^n)/(n.factorial:ℝ)) • a n z.2

theorem borelPolynomialPiece_smooth (a : ℕ→E→V) (n : ℕ) (ha : ContDiff ℝ ∞ (a n)) :
    ContDiff ℝ ∞ (borelPolynomialPiece a n) := by
  have hB : ContDiff ℝ ∞ (borelTimeBump : ℝ→ℝ) := borelTimeBump.contDiff
  have hP : ContDiff ℝ ∞ (fun t : ℝ=>borelTimeBump t*t^n/(n.factorial:ℝ)) :=
    (hB.mul (contDiff_id.pow n)).div_const _
  exact (hP.comp contDiff_fst).smul (ha.comp contDiff_snd)

omit [NormedSpace ℝ E] in
theorem borelPolynomialPiece_compactSupport (a : ℕ→E→V) (n : ℕ)
    (ha : HasCompactSupport (a n)) : HasCompactSupport (borelPolynomialPiece a n) := by
  have hb : IsCompact (tsupport (borelTimeBump : ℝ→ℝ)) := borelTimeBump.hasCompactSupport
  let C := tsupport (borelTimeBump : ℝ→ℝ)×ˢtsupport (a n)
  have hC : IsCompact C := hb.prod ha
  have hS : support (borelPolynomialPiece a n)⊆C := by
    intro z hz
    have hχ : borelTimeBump z.1≠0 := by
      intro h0
      exact hz (by simp [borelPolynomialPiece,h0])
    have hA : a n z.2≠0 := by
      intro h0
      exact hz (by simp [borelPolynomialPiece,h0])
    exact ⟨subset_tsupport _ hχ,subset_tsupport _ hA⟩
  exact hC.of_isClosed_subset isClosed_closure (closure_minimal hS hC.isClosed)

/-- Near the actual endpoint, the scaled cutoff is genuinely identically
one and the time dilation exactly cancels the compensatory power δⁿ. -/
theorem borelScaledPolynomial_timeSlice_germ (a : ℕ→E→V) (n : ℕ) {δ : ℝ}
    (hδ : 0<δ) (x : E) :
    (fun t=>borelScaled (borelPolynomialPiece a n) n δ (t,x)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>(t^n/(n.factorial:ℝ)) • a n x) := by
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  have ht' : |t|≤δ := by
    have h : |t|<δ := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    exact h.le
  have hχ : borelTimeBump (δ⁻¹*t)=1 := by
    apply borelTimeBump.one_of_mem_closedBall
    change dist (δ⁻¹*t) 0≤1
    rw [Real.dist_eq,sub_zero,abs_mul,abs_inv,abs_of_pos hδ,←div_eq_inv_mul,div_le_iff₀ hδ,one_mul]
    exact ht'
  change δ^n • borelPolynomialPiece a n (timeDilation δ (t,x))=_
  rw [timeDilation_apply]
  change δ^n • ((borelTimeBump (δ⁻¹*t)*(δ⁻¹*t)^n/(n.factorial:ℝ)) • a n x)=_
  rw [hχ,one_mul,smul_smul,mul_pow,inv_pow]
  have hFact : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hPow : δ^n≠0 := pow_ne_zero n hδ.ne'
  have hScalar : δ^n*((δ^n)⁻¹*t^n/(n.factorial:ℝ))=t^n/(n.factorial:ℝ) := by
    field_simp
  rw [hScalar]

theorem borelScaledPolynomial_exact_timeJet (a : ℕ→E→V) (n k : ℕ) {δ : ℝ}
    (hδ : 0<δ) (x : E) :
    iteratedDeriv k (fun t=>borelScaled (borelPolynomialPiece a n) n δ (t,x)) 0 =
      if k=n then a n x else 0 := by
  rw [(borelScaledPolynomial_timeSlice_germ a n hδ x).iteratedDeriv_eq k]
  have h : ContDiffAt ℝ k (fun t : ℝ=>t^n/(n.factorial:ℝ)) 0 := by fun_prop
  rw [iteratedDeriv_smul_const h,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
  have hFact : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  by_cases hk : k=n
  · simp [hk,hFact]
  · simp [hk]

#print axioms borelPolynomialPiece_smooth
#print axioms borelPolynomialPiece_compactSupport
#print axioms borelScaledPolynomial_timeSlice_germ
#print axioms borelScaledPolynomial_exact_timeJet
end CannasHarness.Chapter07ActualBorelPolynomialJets
