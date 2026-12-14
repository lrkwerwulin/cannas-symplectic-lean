import CannasHarness.HW23ActualPolarClockReversal
import CannasHarness.HW23ActualFixedRadiusBoundaryContinuity
import CannasHarness.Chapter30MarkedEndpointFTC

/-! The actual HW23 clockwise and forward endpoint periods do not
depend on where each of the two real full turns starts. The mesh,
primitive and radian normalization are the already accepted ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryPeriodSeam

open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarClockReversal

local notation "T" => (2 * Real.pi)

/-- Exact translation of the old signed finite mesh, at every n and
with potentially reversed or equal endpoints. -/
theorem marked_endpoint_sum_translate_actual (f : ℝ → ℝ) (n : ℕ) (a b t : ℝ) :
    markedEndpointSum f n (a+t) (b+t) =
      markedEndpointSum (fun x : ℝ => f (x+t)) n a b := by
  have he : f ∘ markedClockBetween (a+t) (b+t) =
      (fun x : ℝ => f (x+t)) ∘ markedClockBetween a b := by
    funext x
    change f (markedClockBetween (a+t) (b+t) x) =
      f (markedClockBetween a b x + t)
    congr 1
    unfold markedClockBetween
    ring
  rw [markedEndpointSum,markedEndpointSum,he,show b+t-(a+t)=b-a by ring]

/-- Pass the exact finite translation through the same signed endpoint
limit, independently of the relative order of the real endpoints. -/
theorem marked_endpoint_integral_translate_actual {f : ℝ → ℝ} (hf : Continuous f)
    (a b t : ℝ) :
    markedEndpointIntegral f (a+t) (b+t) =
      markedEndpointIntegral (fun x : ℝ => f (x+t)) a b := by
  have hl := marked_endpoint_sum_tendsto
    (isCompact_Icc (a := min (a+t) (b+t)) (b := max (a+t) (b+t)))
    (convex_Icc _ _) hf.continuousOn
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  have hshift : Continuous (fun x : ℝ => f (x+t)) := hf.comp (continuous_id.add continuous_const)
  have hr := marked_endpoint_sum_tendsto
    (isCompact_Icc (a := min a b) (b := max a b))
    (convex_Icc _ _) hshift.continuousOn
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  exact tendsto_nhds_unique hl (hr.congr (fun n => (marked_endpoint_sum_translate_actual f n a b t).symm))

private theorem endpoint_cocycle_real {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    markedEndpointIntegral f a c =
      markedEndpointIntegral f a b + markedEndpointIntegral f b c := by
  let l := min a (min b c)
  let u := max a (max b c)
  have ha : a ∈ Icc l u := ⟨min_le_left _ _,le_max_left _ _⟩
  have hb : b ∈ Icc l u := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩
  have hc : c ∈ Icc l u := ⟨(min_le_right _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  exact marked_endpoint_integral_add isCompact_Icc (convex_Icc l u) hf.continuousOn ha hb hc

/-- A real signed endpoint period is independent of its cut. The proof
uses the above exact mesh shift and the original signed endpoint cocycle. -/
theorem marked_endpoint_integral_period_seam {f : ℝ → ℝ} (hf : Continuous f)
    {L : ℝ} (hP : Periodic f L) (a : ℝ) :
    markedEndpointIntegral f a (a+L) = markedEndpointIntegral f 0 L := by
  let J := markedEndpointIntegral f
  have hShift : J L (a+L) = J 0 a := by
    have h := marked_endpoint_integral_translate_actual hf 0 a L
    rw [zero_add,show (fun t => f (t+L)) = f from funext hP] at h
    exact h
  have h₀ : J 0 0 = 0 := by simp [J,markedEndpointIntegral]
  have hCancel := endpoint_cocycle_real hf 0 a 0
  change J 0 0 = J 0 a + J a 0 at hCancel
  rw [h₀] at hCancel
  have hAL : J a L = J a 0 + J 0 L := endpoint_cocycle_real hf a 0 L
  change J a (a+L) = J 0 L
  calc
    _ = J a L + J L (a+L) := endpoint_cocycle_real hf _ _ _
    _ = J a 0 + J 0 L + J 0 a := by rw [hShift,hAL]
    _ = _ := by linarith only [hCancel]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => (𝓘(ℝ,E))
local notation "c" p:max => (extChartAt IE p)

omit [IsManifold IE ∞ M] [AddAction RadianCircle M] in
private theorem ordinaryGeoSphere_target (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    {r : ℝ} (hr : 0 < r) (hB : closedBall ((c p) p) r ⊆ (c p).target) (t : ℝ) :
    actualExcisionOrdinaryPolar p e (r,t) ∈ (c p).target := by
  apply hB
  change (c p) p + r • e.symm (ordinaryUnitClock t) ∈ closedBall ((c p) p) r
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,e.symm.norm_map,ordinaryUnitClock_norm,mul_one]

/-- Negative angular velocity gives the *original* clockwise
coefficient at every real time, not just the marked fundamental interval. -/
theorem actualClockwisePrimitiveCoeff_fullPeriod (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (μ : M → ℝ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 < r) (hB : closedBall ((c p) p) r ⊆ (c p).target) :
    Periodic (actualClockwisePrimitiveCoeff p e μ G r) T := by
  let C := actualClockwisePrimitiveCoeff p e μ G r
  let Q := actualForwardPolarMomentCoefficient p e G μ r
  have hNeg (u : ℝ) : Q (-u) = -C u :=
    actualExcisionPolarMomentPrimitive_angular_clockwise p e G μ r u (ordinaryGeoSphere_target p e hr hB (-u))
  intro t
  have hPer := (actualForwardPolarMomentCoefficient_periodic_at p e G μ r (-(t+T))
    (ordinaryGeoSphere_target p e hr hB (-(t+T)))).2
  change Q (-(t+T)+T) = Q (-(t+T)) at hPer
  rw [show -(t+T)+T = -t by ring,hNeg t,hNeg (t+T)] at hPer
  exact (neg_inj.mp hPer).symm

/-- The same fixed-radius clockwise endpoint period is recovered at
every real seam. The true forward endpoint value at every *different*
real seam is its negative. Exact geometry ensures continuity; it is
not posited for a replacement coefficient. -/
theorem actualBoundaryPeriod_arbitrarySeams (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (μ : M → ℝ) (hμ : Continuous μ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (c p).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    {r : ℝ} (hr : 0 < r) (hB : closedBall ((c p) p) r ⊆ (c p).target)
    (hX : ∀ t : ℝ, actualNativeRadianField (E := E) (actualClockwiseNativeCircle p e r t) ≠ 0)
    (a b : ℝ) :
    markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G r) a (a+T) =
      actualClockwisePrimitiveFiniteMeshIntegral p e μ G r ∧
    markedEndpointIntegral (actualForwardPolarMomentCoefficient p e G μ r) b (b+T) =
      -actualClockwisePrimitiveFiniteMeshIntegral p e μ G r := by
  let C := actualClockwisePrimitiveCoeff p e μ G r
  let Q := actualForwardPolarMomentCoefficient p e G μ r
  have hy (t : ℝ) := ordinaryGeoSphere_target p e hr hB t
  have hC : Continuous C := continuousOn_univ.mp
    (actualClockwisePrimitiveCoeff_continuousOn p e hA μ hμ G hG hPos r univ
      (fun t _ => hy (-t)) (fun t _ => hX t))
  have hQneg (t : ℝ) : Q t = -C (-t) := by
    have h := actualExcisionPolarMomentPrimitive_angular_clockwise p e G μ r (-t) (hy (-(-t)))
    change Q (-(-t)) = -C (-t) at h
    rwa [neg_neg] at h
  have hQ : Continuous Q :=
    ((hC.comp continuous_neg).neg).congr (fun t => (hQneg t).symm)
  have hQPer : Periodic Q T := fun t =>
    (actualForwardPolarMomentCoefficient_periodic_at p e G μ r t (hy t)).2
  refine ⟨marked_endpoint_integral_period_seam hC (actualClockwisePrimitiveCoeff_fullPeriod p e μ G hr hB) a,?_⟩
  exact (marked_endpoint_integral_period_seam hQ hQPer b).trans
    (actualForwardPolarMomentEndpoint_eq_neg_clockwise p e G μ r (fun t _ => hy t) hQ.continuousOn)

#print axioms marked_endpoint_sum_translate_actual
#print axioms marked_endpoint_integral_translate_actual
#print axioms marked_endpoint_integral_period_seam
#print axioms actualClockwisePrimitiveCoeff_fullPeriod
#print axioms actualBoundaryPeriod_arbitrarySeams
end CannasHarness.Smooth.HW23ActualBoundaryPeriodSeam
