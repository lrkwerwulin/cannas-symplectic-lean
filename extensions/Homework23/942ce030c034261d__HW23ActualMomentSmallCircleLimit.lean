import CannasHarness.HW23ActualSmallCircleMetricLimit

/-! Multiply the proved genuine local metric contraction by the
continuous original moment function along the same actual shrinking
native circles. No integration or Stokes theorem is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMomentSmallCircleLimit
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

omit [IsManifold IE ∞ M] [AddAction RadianCircle M] in
/-- Any continuous actual scalar at the fixed point is approached
uniformly on these same, genuine inverse-chart circles. The ordinary
radian time parameter ranges over the whole real line. -/
theorem actualMomentAlongSmallCircle_uniform (μ : M → ℝ) (hμ : ContinuousAt μ p) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
      |μ ((c).symm (ordinaryFixedPointChartCircle p e r t)) - μ p| < ε := by
  have hp : p ∈ (c).source := mem_extChartAt_source p
  have hInv : (c).symm z₀ = p := (c).left_inv hp
  have hμ' : ContinuousAt μ ((c).symm z₀) := by rwa [hInv]
  have hC := hμ'.comp (continuousAt_extChartAt_symm (I := IE) p)
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := (Metric.continuousAt_iff
    (f := μ ∘ (c).symm) (a := z₀)).mp hC ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd t
  have hDist : dist (ordinaryFixedPointChartCircle p e r t) z₀ < δ := by
    change dist (z₀ + r • e.symm (ordinaryUnitClock t)) z₀ < δ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
    exact hrd
  have hh := hU hDist
  change dist (μ ((c).symm (ordinaryFixedPointChartCircle p e r t))) (μ ((c).symm z₀)) < ε at hh
  rw [hInv,Real.dist_eq] at hh
  exact hh

variable
  (hA : ActualRadianActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

include hA hFix hFinite hFree in
/-- The actual coefficient of the original moment times the actual
normalized connection, evaluated on the native inverse-chart circle
velocity, tends uniformly to μ(p)/n with the same signed primitive
weight from that genuine action. No line or surface integral is claimed. -/
theorem actualMomentNormalizedContraction_smallCircle_uniform
    (μ : M → ℝ) (hμ : ContinuousAt μ p)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (diag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hG : ContinuousAt (fun y : E =>
      ‖ordinaryChartMetric p G y - ordinaryChartMetric p G z₀‖) z₀) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
        let y := ordinaryFixedPointChartCircle p e r t
        let q := (c).symm y
        let γdot := (show ℝ →L[ℝ] E from mfderiv IR IE
          (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) t) 1
        y ∈ (c).target ∧ actualNativeRadianField (E := E) q ≠ 0 ∧
        |μ q * actualNativeNormalizedCovector G q γdot - μ p / (n : ℝ)| < ε := by
  obtain ⟨n,hn,hTheta⟩ :=
    actualSmallCircleNormalizedMetric_contraction_uniform p e hA hFix hFinite hFree G diag invAt hG
  refine ⟨n,hn,?_⟩
  intro ε hε
  let m := |μ p| + 2
  have hm : 0 < m := by dsimp [m]; linarith [abs_nonneg (μ p)]
  let η := min 1 (ε/(2*m))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hmη : m*η ≤ ε/2 := by
    have hh : η ≤ ε/(2*m) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 2*m by positivity)).mp hh
    linarith
  obtain ⟨d,hd,hT⟩ := hTheta η hη
  obtain ⟨b,hb,hM⟩ := actualMomentAlongSmallCircle_uniform p e μ hμ η hη
  refine ⟨min d b,lt_min hd hb,?_⟩
  intro r hr hrd t
  have hrd' : r < d := hrd.trans_le (min_le_left _ _)
  have hrb : r < b := hrd.trans_le (min_le_right _ _)
  obtain ⟨hy,hMoving,_,_,hTerr⟩ := hT r hr hrd' t
  refine ⟨hy,hMoving,?_⟩
  let y := ordinaryFixedPointChartCircle p e r t
  let q := (c).symm y
  let x := (show ℝ →L[ℝ] E from mfderiv IR IE
    (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) t) 1
  let θ := actualNativeNormalizedCovector G q x
  let l := (n : ℝ)⁻¹
  have hMerr : |μ q - μ p| < η := hM r hr hrb t
  have hTsmall : |θ-l| < η := hTerr
  have hl : |l| = 1 := by
    dsimp [l]
    rcases hn with rfl | rfl <;> norm_num
  have hθ : |θ| ≤ 2 := by
    calc
      |θ| = |(θ-l)+l| := by rw [sub_add_cancel]
      _ ≤ |θ-l| + |l| := abs_add_le _ _
      _ ≤ 2 := by rw [hl]; linarith
  change |μ q * θ - μ p / (n : ℝ)| < ε
  rw [div_eq_mul_inv]
  have hEq : μ q * θ - μ p * (n : ℝ)⁻¹ = (μ q-μ p)*θ + μ p*(θ-l) := by
    dsimp [l]
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul]
  calc
    |μ q-μ p| * |θ| + |μ p| * |θ-l| ≤ η*2 + |μ p| * η := by
      exact add_le_add (mul_le_mul hMerr.le hθ (abs_nonneg _) hη.le)
        (mul_le_mul_of_nonneg_left hTsmall.le (abs_nonneg _))
    _ = m*η := by dsimp [m]; ring
    _ ≤ ε/2 := hmη
    _ < ε := by linarith

#print axioms actualMomentAlongSmallCircle_uniform
#print axioms actualMomentNormalizedContraction_smallCircle_uniform
end CannasHarness.Smooth.HW23ActualMomentSmallCircleLimit
