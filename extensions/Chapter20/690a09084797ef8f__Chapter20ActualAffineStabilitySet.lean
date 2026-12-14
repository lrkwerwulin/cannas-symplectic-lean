import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
Cannas da Silva Proposition 20.5 and Homework 15 #4(a): the exact
stability set of affine tilts is open and convex. Stability here is
the book's condition (d), not an assumed quadratic growth condition.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Bornology Topology
open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualAffineStabilitySet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "D" => (V →L[ℝ] ℝ)

def tilt (F : V → ℝ) (l : D) (x : V) : ℝ := F x - l x

/-- This is the printed stable tilt condition using its norm-to-infinity
criterion, without any stronger growth or inverse hypothesis. -/
def stableSet (F : V → ℝ) : Set D :=
  {l | ∀ A : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → A ≤ tilt F l x}

theorem mem_stableSet_iff_tendsto (F : V → ℝ) (l : D) :
    l ∈ stableSet F ↔ Tendsto (tilt F l) (cobounded V) atTop := by
  rw [tendsto_atTop]
  constructor
  · intro h A
    obtain ⟨R,hR⟩ := h A
    exact (eventually_cobounded_le_norm R).mono hR
  · intro h A
    obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp (h A)
    exact ⟨R,hR⟩

/-- The chord bound for a real differentiable function with monotone
derivative, using the actual slopes on both subintervals. -/
theorem unit_chord (g : ℝ → ℝ) (hg : Differentiable ℝ g) (hm : Monotone (deriv g))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    g t ≤ (1 - t) * g 0 + t * g 1 := by
  by_cases h0 : t = 0
  · subst t
    simp
  by_cases h1 : t = 1
  · subst t
    simp
  have hp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hq : t < 1 := lt_of_le_of_ne ht1 h1
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope g hp hg.continuous.continuousOn hg.differentiableOn
  obtain ⟨d,hd,hd'⟩ := exists_deriv_eq_slope g hq hg.continuous.continuousOn hg.differentiableOn
  have hcompare := hm (hc.2.trans hd.1).le
  rw [hc',hd',sub_zero] at hcompare
  have hcross := (div_le_div_iff₀ hp (sub_pos.mpr hq)).mp hcompare
  nlinarith only [hcross]

/-- The book's directional Hessian positivity yields the global Jensen
inequality on actual affine line segments. -/
theorem convexOn_of_book_hessian (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    ConvexOn ℝ univ F := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let v := y - x
  let line := fun t : ℝ => x + t • v
  let g : ℝ → ℝ := F ∘ line
  let dg := fun t : ℝ => fderiv ℝ F (line t) v
  have hLd (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hD (t : ℝ) : HasDerivAt g (dg t) t :=
    ((hF.differentiable (by simp) (line t)).hasFDerivAt).comp_hasDerivAt t (hLd t)
  have hG : Differentiable ℝ g := fun t => (hD t).differentiableAt
  have hSmoothGrad : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hFD := hSmoothGrad.differentiable (by simp)
  have hD2 (t : ℝ) : HasDerivAt dg (fderiv ℝ (fderiv ℝ F) (line t) v v) t := by
    have h := (hFD (line t)).hasFDerivAt.comp_hasDerivAt t (hLd t)
    simpa only [dg,Function.comp_apply,map_zero,add_zero] using h.clm_apply (hasDerivAt_const t v)
  have hm' : Monotone dg := by
    apply monotone_of_deriv_nonneg (fun t => (hD2 t).differentiableAt)
    intro t
    rw [(hD2 t).deriv]
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos (line t) v hv).le
  have he : deriv g = dg := funext fun t => (hD t).deriv
  have hm : Monotone (deriv g) := by rw [he]; exact hm'
  have hb1 : b ≤ 1 := by linarith
  have hx : line 0 = x := by simp [line]
  have hy : line 1 = y := by simp [line,v]
  have ha' : 1 - b = a := by linarith
  have hz : line b = a • x + b • y := by
    dsimp [line,v]
    calc
      x + b • (y - x) = (1 - b) • x + b • y := by
        rw [smul_sub,sub_smul,one_smul]
        abel
      _ = a • x + b • y := by rw [ha']
  have h := unit_chord g hG hm b hb hb1
  change F (line b) ≤ (1 - b) * F (line 0) + b * F (line 1) at h
  rw [hx,hy,hz,ha'] at h
  simpa only [smul_eq_mul] using h

/-- Coercivity of one original affine tilt plus convexity strengthens to
a quantitative positive linear radial margin outside a ball. -/
theorem stableTilt_linear_margin (F : V → ℝ) (hF : ConvexOn ℝ univ F) (l : D)
    (hl : l ∈ stableSet F) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x : V, R ≤ ‖x‖ →
      F 0 + c * ‖x‖ ≤ tilt F l x := by
  obtain ⟨r,hr⟩ := hl (F 0 + 1)
  let R := max 1 r
  have hR : 0 < R := (zero_lt_one' ℝ).trans_le (le_max_left 1 r)
  refine ⟨1/R,R,one_div_pos.mpr hR,hR,?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := hR.trans_le hx
  let t : ℝ := R / ‖x‖
  have ht : 0 < t := div_pos hR hn
  have ht1 : t ≤ 1 := (div_le_one hn).mpr hx
  have hnorm : ‖t • x‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ R hn.ne'
  have hThreshold : F 0 + 1 ≤ tilt F l (t • x) :=
    hr (t • x) (hnorm.symm ▸ (show r ≤ R from le_max_right 1 r))
  have hBound : F (t • x) ≤ (1 - t) * F 0 + t * F x := by
    have h := hF.2 (show (0 : V) ∈ (univ : Set V) from trivial)
      (mem_univ x) (sub_nonneg.mpr ht1) ht.le (show 1 - t + t = 1 by ring)
    simpa only [smul_zero,zero_add,smul_eq_mul] using h
  have hProd : 1 ≤ t * (tilt F l x - F 0) := by
    unfold tilt at hThreshold ⊢
    rw [map_smul,smul_eq_mul] at hThreshold
    nlinarith only [hThreshold,hBound]
  have hDiv : 1 ≤ (R * (tilt F l x - F 0)) / ‖x‖ := by
    change 1 ≤ (R / ‖x‖) * (tilt F l x - F 0) at hProd
    rw [div_mul_eq_mul_div₀] at hProd
    exact hProd
  have hMul : ‖x‖ ≤ (tilt F l x - F 0) * R := by
    have h := (le_div_iff₀ hn).mp hDiv
    simpa only [one_mul,mul_one,mul_comm] using h
  have hLower := (div_le_iff₀ hR).mpr hMul
  rw [one_div_mul_eq_div]
  linarith only [hLower]

/-- The exact stable set is convex, with no smoothness assumption needed
for this half of the result. -/
theorem stableSet_convex (F : V → ℝ) : Convex ℝ (stableSet F) := by
  intro l hl k hk a b ha hb hab B
  obtain ⟨r,hr⟩ := hl B
  obtain ⟨s,hs⟩ := hk B
  refine ⟨max r s,?_⟩
  intro x hx
  have h₁ := mul_le_mul_of_nonneg_left (hr x ((le_max_left r s).trans hx)) ha
  have h₂ := mul_le_mul_of_nonneg_left (hs x ((le_max_right r s).trans hx)) hb
  have hsum := add_le_add h₁ h₂
  change B ≤ tilt F (a • l + b • k) x
  unfold tilt at hsum ⊢
  simp only [add_apply,smul_apply,smul_eq_mul]
  nlinarith only [hsum,congrArg (fun u : ℝ => u * B) hab,
    congrArg (fun u : ℝ => u * F x) hab]

/-- The stable set is open using an actual operator norm perturbation
bound and the positive linear margin, not compactness of the whole
unbounded domain. -/
theorem stableSet_open (F : V → ℝ) (hF : ConvexOn ℝ univ F) : IsOpen (stableSet F) := by
  rw [Metric.isOpen_iff]
  intro l hl
  obtain ⟨c,R,hc,hR,hG⟩ := stableTilt_linear_margin F hF l hl
  have hc₂ : 0 < c/2 := half_pos hc
  refine ⟨c/2,hc₂,?_⟩
  intro k hk
  have hDist : ‖k - l‖ < c/2 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hk
  intro B
  refine ⟨max R ((B - F 0)/(c/2)),?_⟩
  intro x hx
  have hK : k x - l x ≤ (c/2)*‖x‖ := by
    calc
      k x - l x = (k - l) x := (sub_apply k l x).symm
      _ ≤ ‖(k-l) x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖k-l‖ * ‖x‖ := (k-l).le_opNorm x
      _ ≤ (c/2)*‖x‖ := mul_le_mul_of_nonneg_right hDist.le (norm_nonneg x)
  have hMain := hG x ((le_max_left R _).trans hx)
  have hsize := (div_le_iff₀ hc₂).mp ((le_max_right R ((B - F 0)/(c/2))).trans hx)
  unfold tilt at hMain ⊢
  nlinarith only [hMain,hsize,hK]

/-- Original Proposition 20.5: positive directional Hessian as in the
book, and the unmodified affine-tilt stability set. -/
theorem original_prop20_5 (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    IsOpen (stableSet F) ∧ Convex ℝ (stableSet F) :=
  ⟨stableSet_open F (convexOn_of_book_hessian F hF hpos),stableSet_convex F⟩

#print axioms mem_stableSet_iff_tendsto
#print axioms convexOn_of_book_hessian
#print axioms stableTilt_linear_margin
#print axioms stableSet_convex
#print axioms stableSet_open
#print axioms original_prop20_5

end CannasHarness.Chapter20ActualAffineStabilitySet
