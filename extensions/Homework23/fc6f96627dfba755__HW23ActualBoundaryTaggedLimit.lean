import CannasHarness.HW23ActualInnerBoundaryOrientation
import CannasHarness.HW23ActualMomentSmallCircleLimit

/-! Full-turn finite tagged sums on the verified native inner-boundary parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped BigOperators Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualMomentSmallCircleLimit
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- A full turn, with an actual ordered subdivision and tags between
successive endpoints. Only the first N intervals enter the sum. -/
structure RadianTaggedPartition (N : ℕ) where
  point : ℕ → ℝ
  tag : ℕ → ℝ
  mono : Monotone point
  first : point 0 = 0
  last : point N = 2*Real.pi
  tag_mem : ∀ i < N, tag i ∈ Icc (point i) (point (i+1))

def RadianTaggedPartition.width {N : ℕ} (P : RadianTaggedPartition N) (i : ℕ) : ℝ :=
  P.point (i+1) - P.point i

theorem RadianTaggedPartition.width_nonneg {N : ℕ} (P : RadianTaggedPartition N) (i : ℕ) :
    0 ≤ P.width i :=
  sub_nonneg.mpr (P.mono (Nat.le_succ i))

theorem RadianTaggedPartition.sum_width {N : ℕ} (P : RadianTaggedPartition N) :
    ∑ i ∈ Finset.range N, P.width i = 2*Real.pi := by
  rw [show (∑ i ∈ Finset.range N, P.width i) = P.point N-P.point 0 from
    Finset.sum_range_sub P.point N,P.last,P.first,sub_zero]

variable [AddAction RadianCircle M]

/-- Evaluate the literal expression −μθ on the native clockwise loop
velocity. Under the separate Hamiltonian and metric-invariance conditions
this is the surface primitive; no exterior derivative is asserted here. -/
def actualClockwisePrimitiveCoeff (μ : M → ℝ) (G : M → E →L[ℝ] E →L[ℝ] ℝ) (r t : ℝ) : ℝ :=
  let q := actualClockwiseNativeCircle p e r t
  let v := (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1
  Neg.neg (μ q * actualNativeNormalizedCovector G q v)

/-- This is a finite tagged sum, not a line integral. -/
def actualClockwisePrimitiveTaggedSum (μ : M → ℝ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (r : ℝ) {N : ℕ} (P : RadianTaggedPartition N) : ℝ :=
  ∑ i ∈ Finset.range N, P.width i * actualClockwisePrimitiveCoeff p e μ G r (P.tag i)

variable
  (hA : ActualRadianActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

include hA hFix hFinite hFree in
/-- With the proved inner-boundary parameter sign, the true finite
tagged sums for −μθ tend to 2π μ(p)/n as the excision radius shrinks.
One choice of small radius works for every number of intervals and
every choice of tags; no mesh limit or fixed-radius integral is used. -/
theorem actualInnerBoundary_primitiveTagged_uniform
    (μ : M → ℝ) (hμ : ContinuousAt μ p)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (diag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hG : ContinuousAt (fun y : E =>
      ‖ordinaryChartMetric p G y - ordinaryChartMetric p G z₀‖) z₀) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
        (∀ t : ℝ, ordinaryFixedPointChartCircle p e r (-t) ∈ (c).target ∧
          actualNativeRadianField (E := E) (actualClockwiseNativeCircle p e r t) ≠ 0 ∧
          actualInnerBoundaryFrameDet p e r t = r) ∧
        ∀ (N : ℕ) (P : RadianTaggedPartition N),
          |actualClockwisePrimitiveTaggedSum p e μ G r P -
            (2*Real.pi)*(μ p/(n : ℝ))| < ε := by
  obtain ⟨n,hn,hLim⟩ :=
    actualMomentNormalizedContraction_smallCircle_uniform p e hA hFix hFinite hFree μ hμ G diag invAt hG
  refine ⟨n,hn,?_⟩
  intro ε he
  let T := 2*Real.pi
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  let ξ := (ε/2)/T
  have hξ : 0 < ξ := div_pos (half_pos he) hT
  obtain ⟨δ,hδ,hU⟩ := hLim ξ hξ
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd
  refine ⟨?_,?_⟩
  · intro t
    obtain ⟨hy,hMoving,_⟩ := hU r hr hrd (-t)
    exact ⟨hy,hMoving,(actualInnerBoundary_chartOrientedPair p e r t hy).1⟩
  intro N P
  let K := μ p/(n : ℝ)
  let F := actualClockwisePrimitiveCoeff p e μ G r
  have hF (t : ℝ) : |F t - K| < ξ := by
    obtain ⟨hy,_hne,hh⟩ := hU r hr hrd (-t)
    change |-(μ (actualClockwiseNativeCircle p e r t) *
      actualNativeNormalizedCovector G (actualClockwiseNativeCircle p e r t)
        ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)) - K| < ξ
    rw [actualClockwiseNativeCircle_velocity p e r t hy,map_neg,mul_neg,neg_neg]
    exact hh
  have hsum : ∑ i ∈ Finset.range N, P.width i = T := P.sum_width
  change |(∑ i ∈ Finset.range N, P.width i * F (P.tag i)) - T*K| < ε
  have hdif : (∑ i ∈ Finset.range N, P.width i * F (P.tag i)) - T*K =
      ∑ i ∈ Finset.range N, P.width i * (F (P.tag i) - K) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum]
  rw [hdif]
  calc
    |∑ i ∈ Finset.range N, P.width i * (F (P.tag i) - K)| ≤
        ∑ i ∈ Finset.range N, |P.width i * (F (P.tag i) - K)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, P.width i * ξ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (P.width_nonneg i)]
      exact mul_le_mul_of_nonneg_left (hF (P.tag i)).le (P.width_nonneg i)
    _ = T*ξ := by rw [← Finset.sum_mul,hsum]
    _ = ε/2 := by dsimp [ξ]; field_simp [hT.ne']
    _ < ε := by linarith

#print axioms RadianTaggedPartition.sum_width
#print axioms actualInnerBoundary_primitiveTagged_uniform
end CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
