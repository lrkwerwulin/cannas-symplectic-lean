import CannasHarness.HW23ActualPolarMomentPrimitive
import CannasHarness.HW23ActualInnerBoundaryFiniteMeshIntegral
import CannasHarness.Chapter30MarkedEndpointMeshCut

/-! The original positive angular primitive and independently measured
clockwise primitive have exactly opposite endpoint-mesh flux, via real
full-radian periodicity and exact reflected finite meshes. There is no
new definition of the historical clockwise integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarClockReversal
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive

local notation "T" => (2 * Real.pi)
local notation "P" => (ℝ × ℝ)
local notation "vT" => ((0,1):P)

private theorem endpointIntegral_eqOn_pos {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b)) (heq : EqOn f g (Icc 0 b)) :
    markedEndpointIntegral f 0 b = markedEndpointIntegral g 0 b := by
  have h := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 b) hf hg
    (a := 0) (b := b) (C := 0) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ (fun u hu => by
      rw [heq (markedClockBetween_mapsTo (convex_Icc 0 b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hu),
        sub_self,norm_zero])
  rwa [mul_zero,norm_le_zero_iff,sub_eq_zero] at h

private theorem endpointIntegral_neg_pos {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) :
    markedEndpointIntegral (fun t => -f t) 0 b = -markedEndpointIntegral f 0 b := by
  have h := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hf
    (a := 0) (b := b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
  have hg := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hf.neg
    (a := 0) (b := b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
  refine tendsto_nhds_unique hg (h.neg.congr (fun n => ?_))
  simp only [markedEndpointSum,CannasHarness.Smooth.Ch11ActualRadialMesh.meshAverage,
    Function.comp_def,Finset.sum_neg_distrib,smul_neg]

private theorem reflect_mapsTo {b : ℝ} : MapsTo (fun t : ℝ => b-t) (Icc 0 b) (Icc 0 b) :=
  fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

/-- Exact reflection of the input of a finite endpoint mesh replaces
its clock by the verified reversed clock, with the negative width.
This is a finite identity, including n=0. -/
theorem actualReflectedEndpointSum_eq_neg_reverse (f : ℝ → ℝ) (b : ℝ) (n : ℕ) :
    markedEndpointSum (fun t => f (b-t)) n 0 b = -markedEndpointSum f n b 0 := by
  have he : (fun t => f (b-t)) ∘ markedClockBetween 0 b = f ∘ markedClockBetween b 0 := by
    funext t
    change f (b - markedClockBetween 0 b t) = f (markedClockBetween b 0 t)
    congr 1
    unfold markedClockBetween
    ring
  rw [markedEndpointSum,markedEndpointSum,he,zero_sub,sub_zero,neg_smul,neg_neg]

/-- Reflection preserves the endpoint mesh integral of a scalar on a
positive interval. The old oriented endpoint reversal is used, not
reproved; the new input reflection is exact at every mesh size. -/
theorem actualReflectedEndpointIntegral_eq {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) :
    markedEndpointIntegral (fun t => f (b-t)) 0 b = markedEndpointIntegral f 0 b := by
  have hc : Continuous (fun t : ℝ => b-t) := continuous_const.sub continuous_id
  have hg : ContinuousOn (fun t => f (b-t)) (Icc 0 b) := hf.comp hc.continuousOn reflect_mapsTo
  have h₀ : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have h₁ : b ∈ Icc 0 b := ⟨hb,le_rfl⟩
  have h := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hf h₁ h₀
  have hr := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hg h₀ h₁
  have he := tendsto_nhds_unique hr
    (h.neg.congr (fun n => (actualReflectedEndpointSum_eq_neg_reverse f b n).symm))
  rw [marked_endpoint_integral_reverse isCompact_Icc (convex_Icc 0 b) hf h₀ h₁,neg_neg] at he
  exact he

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,P)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "Y" => actualExcisionOrdinaryPolar p e
local notation "J" => actualExcisionNativePolar p e

/-- The literal full positive radian turn of the original polar clock,
not a chosen or normalized alternate angular parameter. -/
theorem actualOrdinaryUnitClock_full_period : Periodic ordinaryUnitClock T := by
  intro t
  have hA : Complex.I * ((2*Real.pi : ℝ) : ℂ) = 2*(Real.pi : ℂ)*Complex.I := by
    push_cast
    ring
  change Complex.exp (Complex.I * ((t+2*Real.pi : ℝ) : ℂ)) =
    Complex.exp (Complex.I * (t : ℂ))
  rw [Complex.ofReal_add,mul_add,hA]
  exact Complex.exp_periodic _

/-- Angular coefficient in the actual positive radian direction. -/
def actualForwardPolarMomentCoefficient
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r t : ℝ) : ℝ :=
  actualExcisionPolarMomentPrimitive p e G μ (r,t) vT

private theorem actualForwardPolarMomentCoefficient_apply
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r t : ℝ)
    (h : Y (r,t) ∈ (c).target) :
    actualForwardPolarMomentCoefficient p e G μ r t =
    -(μ (J (r,t))) * actualNativeNormalizedCovector G (J (r,t))
      (ordinaryChartInverseD p (Y (r,t)) (r • e.symm (Complex.I * ordinaryUnitClock t))) := by
  change -(μ (J (r,t))) * actualNativeNormalizedCovector G (J (r,t))
      ((show P →L[ℝ] E from mfderiv IP IE J (r,t)) vT) = _
  have hVel := ordinaryNativeFixedPointCircle_velocity p e r t h
  change (show ℝ →L[ℝ] E from mfderiv IR IE (fun s : ℝ =>
    actualExcisionNativePolarPoint p e r s) t) 1 =
      ordinaryChartInverseD p (Y (r,t)) (r • e.symm (Complex.I * ordinaryUnitClock t)) at hVel
  rw [(actualExcisionNativePolar_tangent_slots p e r t h).2,hVel]

/-- The same native angular primitive returns after a complete actual
radian turn, including its true angular tangent and metric normalization. -/
theorem actualForwardPolarMomentCoefficient_periodic_at
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r t : ℝ)
    (h : Y (r,t) ∈ (c).target) :
    Y (r,t+T) = Y (r,t) ∧
      actualForwardPolarMomentCoefficient p e G μ r (t+T) =
        actualForwardPolarMomentCoefficient p e G μ r t := by
  have hy : Y (r,t+T) = Y (r,t) := by
    change (c) p+r • e.symm (ordinaryUnitClock (t+T)) = (c) p+r • e.symm (ordinaryUnitClock t)
    rw [actualOrdinaryUnitClock_full_period t]
  have h' : Y (r,t+T) ∈ (c).target := hy.symm ▸ h
  refine ⟨hy,?_⟩
  rw [actualForwardPolarMomentCoefficient_apply p e G μ r (t+T) h',
    actualForwardPolarMomentCoefficient_apply p e G μ r t h]
  change -(μ ((c).symm (Y (r,t+T)))) * actualNativeNormalizedCovector G ((c).symm (Y (r,t+T))) _ =
    -(μ ((c).symm (Y (r,t)))) * actualNativeNormalizedCovector G ((c).symm (Y (r,t))) _
  rw [hy,actualOrdinaryUnitClock_full_period t]

/-- On the actual full interval, reflecting t to 2π−t identifies the
true forward coefficient with minus the existing clockwise coefficient.
The point stays in the actual chart because the forward full turn
already does. -/
theorem actualForwardPolarMomentCoefficient_reflect
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (hY : ∀ t ∈ Icc (0:ℝ) T, Y (r,t) ∈ (c).target)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    actualForwardPolarMomentCoefficient p e G μ r (T-t) =
      -actualClockwisePrimitiveCoeff p e μ G r t := by
  have he : -t+T = T-t := by ring
  have hNeg : Y (r,-t) ∈ (c).target := by
    have hPt : Y (r,T-t) = Y (r,-t) := by
      change (c) p+r • e.symm (ordinaryUnitClock (T-t)) = (c) p+r • e.symm (ordinaryUnitClock (-t))
      rw [← he,actualOrdinaryUnitClock_full_period (-t)]
    rw [← hPt]
    exact hY (T-t) (reflect_mapsTo ht)
  rw [← he,(actualForwardPolarMomentCoefficient_periodic_at p e G μ r (-t) hNeg).2]
  exact actualExcisionPolarMomentPrimitive_angular_clockwise p e G μ r t hNeg

/-- Continuity of the positive-radian coefficient and of the actual
measured clockwise coefficient are equivalent on the same full clock. -/
theorem actualForwardPolarMomentCoefficient_continuousOn_iff
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (hY : ∀ t ∈ Icc (0:ℝ) T, Y (r,t) ∈ (c).target) :
    ContinuousOn (actualForwardPolarMomentCoefficient p e G μ r) (Icc 0 T) ↔
      ContinuousOn (actualClockwisePrimitiveCoeff p e μ G r) (Icc 0 T) := by
  have hc : Continuous (fun t : ℝ => T-t) := continuous_const.sub continuous_id
  let Q := actualForwardPolarMomentCoefficient p e G μ r
  let C := actualClockwisePrimitiveCoeff p e μ G r
  constructor
  · intro hQ
    refine (hQ.neg.comp hc.continuousOn reflect_mapsTo).congr (fun t ht => ?_)
    have he := actualForwardPolarMomentCoefficient_reflect p e G μ r hY t ht
    change C t = -Q (T-t)
    change Q (T-t) = -C t at he
    rw [he,neg_neg]
  · intro hC
    refine (hC.neg.comp hc.continuousOn reflect_mapsTo).congr (fun t ht => ?_)
    have he := actualForwardPolarMomentCoefficient_reflect p e G μ r hY (T-t) (reflect_mapsTo ht)
    rw [show T-(T-t)=t by ring] at he
    exact he

/-- The existing fixed-radius clockwise endpoint integral is exactly
minus the forward evaluation of that same intrinsic native primitive.
No independent line integral has been introduced. -/
theorem actualForwardPolarMomentEndpoint_eq_neg_clockwise
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (hY : ∀ t ∈ Icc (0:ℝ) T, Y (r,t) ∈ (c).target)
    (hQ : ContinuousOn (actualForwardPolarMomentCoefficient p e G μ r) (Icc 0 T)) :
    markedEndpointIntegral (actualForwardPolarMomentCoefficient p e G μ r) 0 T =
      -actualClockwisePrimitiveFiniteMeshIntegral p e μ G r := by
  let Q := actualForwardPolarMomentCoefficient p e G μ r
  let C := actualClockwisePrimitiveCoeff p e μ G r
  have hT : 0 ≤ T := (mul_pos (by norm_num) Real.pi_pos).le
  have hC : ContinuousOn C (Icc 0 T) :=
    (actualForwardPolarMomentCoefficient_continuousOn_iff p e G μ r hY).mp hQ
  have hc : Continuous (fun t : ℝ => T-t) := continuous_const.sub continuous_id
  have hRef : ContinuousOn (fun t => Q (T-t)) (Icc 0 T) := hQ.comp hc.continuousOn reflect_mapsTo
  change markedEndpointIntegral Q 0 T = -markedEndpointIntegral C 0 T
  calc
    _ = markedEndpointIntegral (fun t => Q (T-t)) 0 T := (actualReflectedEndpointIntegral_eq hT hQ).symm
    _ = markedEndpointIntegral (fun t => -C t) 0 T :=
      endpointIntegral_eqOn_pos hT hRef hC.neg (actualForwardPolarMomentCoefficient_reflect p e G μ r hY)
    _ = _ := endpointIntegral_neg_pos hT hC

#print axioms actualReflectedEndpointSum_eq_neg_reverse
#print axioms actualReflectedEndpointIntegral_eq
#print axioms actualForwardPolarMomentCoefficient_periodic_at
#print axioms actualForwardPolarMomentCoefficient_reflect
#print axioms actualForwardPolarMomentEndpoint_eq_neg_clockwise
end CannasHarness.Smooth.HW23ActualPolarClockReversal
