import CannasHarness.Chapter06RiemannianGaussRadial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A regularized radial distance has derivative bounded by the
original Riemannian speed even at the center of normal coordinates. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

theorem chartGram_nonneg (h : IsSmoothChartMetric U g) {x₀ : E} (hx : x₀ ∈ U) (v : E) :
    0 ≤ g x₀ v v := by
  by_cases hv : v=0
  · rw [hv,map_zero]
  · exact (h.positive x₀ hx v hv).le

theorem chartGram_CS_sq (h : IsSmoothChartMetric U g) {x₀ : E} (hx : x₀ ∈ U) (v w : E) :
    (g x₀ v w)^2 ≤ g x₀ v v * g x₀ w w := by
  by_cases hv : v=0
  · rw [hv,map_zero]
    simp
  let a := g x₀ v v
  let b := g x₀ v w
  have ha : 0 < a := h.positive x₀ hx v hv
  have hN := chartGram_nonneg h hx (a • w - b • v)
  have hEq : g x₀ (a • w - b • v) (a • w - b • v) =
      a * (a * g x₀ w w - b^2) := by
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
    rw [h.symmetric x₀ hx w v]
    dsimp [a,b]
    ring
  rw [hEq] at hN
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hN ha)

theorem regularized_radial_deriv (h : IsSmoothChartMetric U g)
    {x₀ : E} (hx : x₀ ∈ U) {v : ℝ → E} {v' : E} {t δ : ℝ}
    (hv : HasDerivAt v v' t) (hδ : 0 < δ) :
    HasDerivAt (fun s => Real.sqrt (g x₀ (v s) (v s)+δ^2))
      (g x₀ (v t) v' / Real.sqrt (g x₀ (v t) (v t)+δ^2)) t := by
  let m := g x₀ (v t) v'
  let a := g x₀ (v t) (v t)+δ^2
  have ha : 0 < a := add_pos_of_nonneg_of_pos (chartGram_nonneg h hx (v t)) (sq_pos_of_pos hδ)
  have h₁ : HasDerivAt (fun s => g x₀ (v s)) (g x₀ v') t :=
    (g x₀).hasFDerivAt.comp_hasDerivAt t hv
  have h₂ : HasDerivAt (fun s => g x₀ (v s) (v s)+δ^2) (2*m) t := by
    have he := (h₁.clm_apply hv).add_const (δ^2)
    have hsymm := h.symmetric x₀ hx v' (v t)
    rwa [hsymm,← two_mul] at he
  have h₃ := (Real.hasDerivAt_sqrt ha.ne').comp t h₂
  have hc : (1 / (2 * Real.sqrt a)) * (2*m) = m / Real.sqrt a := by
    have hs := (Real.sqrt_pos.2 ha).ne'
    field_simp
  rw [hc] at h₃
  exact h₃

theorem SprayFlowGerm.regularized_radial_speed_bound [FiniteDimensional ℝ E]
    (h : IsSmoothChartMetric U g) (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) (w : E) {δ : ℝ} (hδ : 0 < δ) :
    |g z.1 z.2 w / Real.sqrt (g z.1 z.2 z.2 + δ^2)| ≤
      Real.sqrt (g (A.exp z) (fderiv ℝ A.exp z (0,w)) (fderiv ℝ A.exp z (0,w))) := by
  let p := A.exp z
  let m := g z.1 z.2 w
  let a := g z.1 z.2 z.2
  let b := g p (fderiv ℝ A.exp z (0,w)) (fderiv ℝ A.exp z (0,w))
  have hp : p ∈ U := A.unitPhase_stays hz (by constructor <;> norm_num)
  have hx : z.1 ∈ U := by
    have hi := A.unitPhase_stays hz (t := 0) (by constructor <;> norm_num)
    simpa only [A.unitPhase_initial hz] using hi
  have ha : 0 ≤ a := chartGram_nonneg h hx z.2
  have hb : 0 ≤ b := chartGram_nonneg h hp _
  have hDen : 0 < Real.sqrt (a+δ^2) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos ha (sq_pos_of_pos hδ))
  have hCS := chartGram_CS_sq h hp (fderiv ℝ A.exp z (0,z.2)) (fderiv ℝ A.exp z (0,w))
  change (g (A.exp z) (fderiv ℝ A.exp z (0,z.2)) (fderiv ℝ A.exp z (0,w)))^2 ≤
    g (A.exp z) (fderiv ℝ A.exp z (0,z.2)) (fderiv ℝ A.exp z (0,z.2)) * b at hCS
  rw [A.gauss_lemma h hz w,A.gauss_lemma h hz z.2] at hCS
  have hSq : m^2 ≤ b * (a+δ^2) := hCS.trans (by nlinarith [mul_nonneg hb (sq_nonneg δ)])
  change |m / Real.sqrt (a+δ^2)| ≤ Real.sqrt b
  rw [abs_div,abs_of_pos hDen,div_le_iff₀ hDen]
  apply (sq_le_sq₀ (abs_nonneg m) (mul_nonneg (Real.sqrt_nonneg b) hDen.le)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt (add_nonneg ha (sq_nonneg δ))]
  exact hSq

#print axioms chartGram_CS_sq
#print axioms regularized_radial_deriv
#print axioms SprayFlowGerm.regularized_radial_speed_bound
end CannasHarness.Smooth.Ch06RiemannianCoordinates
