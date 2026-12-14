import CannasHarness.HW23ActualPolarClockReversal
import CannasHarness.HW23ActualPolarAnnulusEndpointStokes

/-! Identify the true signed annular Ω endpoint mesh flux with the
existing clockwise fixed-radius measurement and its original shrinking
limit. Only the local polar endpoint model is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMeasuredAnnulusFlux
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarClockReversal
open CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokes

local notation "T" => (2 * Real.pi)
local notation "P" => (ℝ × ℝ)
local notation "vT" => ((0,1):P)

private theorem endpointIntegral_sub_pos {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b)) :
    markedEndpointIntegral (fun t => f t-g t) 0 b =
      markedEndpointIntegral f 0 b - markedEndpointIntegral g 0 b := by
  have h₀ : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have h₁ : b ∈ Icc 0 b := ⟨hb,le_rfl⟩
  have hF := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hf h₀ h₁
  have hG := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) hg h₀ h₁
  have h := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 b) (hf.sub hg) h₀ h₁
  refine tendsto_nhds_unique h ((hF.sub hG).congr (fun n => ?_))
  rw [markedEndpointSum,markedEndpointSum,markedEndpointSum,← smul_sub,← marked_mesh_average_sub]
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "Y" => actualExcisionOrdinaryPolar p e
local notation "J" => actualExcisionNativePolar p e

/-- Literal native chart hypotheses at a point of the positive annular
parameter window: a moving point, positive metric and C¹ coefficients. -/
def ActualAnnularPolarMomentData
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (q : P) : Prop :=
  Y q ∈ (c).target ∧
    actualNativeRadianField (E := E) (J q) ≠ 0 ∧
    (∀ v : E, v ≠ 0 → 0 < G (J q) v v) ∧
    ContDiffAt ℝ 1 (ordinaryChartMetric p G) (Y q) ∧
    ContDiffAt ℝ 1 (fun y => μ ((c).symm y)) (Y q)

/-- Literal original Hamiltonian equation at the same native chart
point used by the measured primitive and the annular Ω density. -/
def ActualAnnularPolarHamiltonEquation
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (q : P) : Prop :=
  ∀ v : E, fderiv ℝ (fun z => μ ((c).symm z)) (Y q) v =
    ordinaryChartMetric p Ω (Y q) (actualRadianChartField p (Y q)) v

/-- The very same radial-outer/angular-inner endpoint mesh integral as
the local annulus identity, not a separate measure on the disk. -/
def actualMeasuredAnnularOmegaEndpoint
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) : ℝ :=
  markedEndpointIntegral (fun s => markedEndpointIntegral
    (actualExcisionNativePolarCoefficient p e Ω s) 0 T) a b

/-- Local annular endpoint Ω flux in the old *clockwise* measurement:
the inner clockwise flux minus the outer clockwise flux. -/
theorem actualMeasuredAnnularOmegaEndpoint_eq_clockwise
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hData : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarMomentData p e G μ (s,t))
    (hHam : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarHamiltonEquation p e μ Ω (s,t)) :
    actualMeasuredAnnularOmegaEndpoint p e Ω a b =
      actualClockwisePrimitiveFiniteMeshIntegral p e μ G a -
        actualClockwisePrimitiveFiniteMeshIntegral p e μ G b := by
  let A := actualExcisionPolarMomentPrimitive p e G μ
  let Q := actualForwardPolarMomentCoefficient p e G μ
  let C := actualClockwisePrimitiveFiniteMeshIntegral p e μ G
  have hI := actualPolarAnnulus_local_signedEndpointStokes p e hA G hInv μ Ω hSkew
    a b ha hab hData hHam
  have hQ (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (Q s) (Icc 0 T) := by
    intro t ht
    obtain ⟨hy,hM,hP,hG,hμ⟩ := hData s hs t ht
    have hC := actualExcisionPolarMomentPrimitive_contDiffAt_one p e hA G μ (s,t) hy hM hP hG hμ
    have hArg : ContinuousAt (fun u : ℝ => (s,u)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact ((hC.continuousAt.comp_of_eq hArg rfl).clm_apply continuousAt_const).continuousWithinAt
  have hT : 0 ≤ T := (mul_pos (by norm_num) Real.pi_pos).le
  have ha' : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb' : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hY (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y (s,t) ∈ (c).target := (hData s hs t ht).1
  have hAngle (s : ℝ) (hs : s ∈ Icc a b) :
      markedEndpointIntegral (Q s) 0 T = -C s :=
    actualForwardPolarMomentEndpoint_eq_neg_clockwise p e G μ s (hY s hs) (hQ s hs)
  change actualMeasuredAnnularOmegaEndpoint p e Ω a b =
    markedEndpointIntegral (fun t => Q b t - Q a t) 0 T at hI
  change actualMeasuredAnnularOmegaEndpoint p e Ω a b = C a - C b
  rw [hI,endpointIntegral_sub_pos hT (hQ b hb') (hQ a ha'),hAngle b hb',hAngle a ha']
  ring

/-- With the original finite-fixed/free-away hypotheses, the true
positive annular endpoint Ω flux tends as the inner radius shrinks to
the surveyed fixed-point clockwise value minus the old outer clockwise
measurement. This is still a local polar endpoint comparison. -/
theorem actualMeasuredAnnularOmegaEndpoint_shrinking
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hFinite : (actualSurfaceFixedSet M).Finite)
    (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (μ : M → ℝ) (hμ : Continuous μ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (c).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    (diag : ∀ v : E, G p v v = ‖v‖^2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hInv : ActualRadianMetricInvariant G)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (b : ℝ) (hb : 0 < b)
    (hData : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarMomentData p e G μ (s,t))
    (hHam : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarHamiltonEquation p e μ Ω (s,t)) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      Tendsto (fun a => actualMeasuredAnnularOmegaEndpoint p e Ω a b)
        (𝓝[Ioi (0:ℝ)] 0)
        (𝓝 (T*(μ p/(n:ℝ)) - actualClockwisePrimitiveFiniteMeshIntegral p e μ G b)) := by
  obtain ⟨n,hn,hOld⟩ := actualInnerBoundary_primitiveFiniteMesh_limit p e hA hFix hFinite hFree
    μ hμ G hG hPos diag invAt
  refine ⟨n,hn,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hError⟩ := hOld ε hε
  have hNear : ∀ᶠ a : ℝ in 𝓝[Ioi (0:ℝ)] 0, a < min δ b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ hb))
  have hp : ∀ᶠ a : ℝ in 𝓝[Ioi (0:ℝ)] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [hp,hNear] with a ha' hSmall
  have hab : a < b := hSmall.trans_le (min_le_right _ _)
  have haδ : a < δ := hSmall.trans_le (min_le_left _ _)
  have hs (s : ℝ) (hs' : s ∈ Icc a b) : s ∈ Ioc (0:ℝ) b :=
    ⟨ha'.trans_le hs'.1,hs'.2⟩
  have hBridge := actualMeasuredAnnularOmegaEndpoint_eq_clockwise p e hA G hInv μ Ω hSkew
    a b ha' hab (fun s hs' => hData s (hs s hs')) (fun s hs' => hHam s (hs s hs'))
  rw [Real.dist_eq,hBridge,sub_sub_sub_cancel_right]
  exact (hError a ha' haδ).2.2

#print axioms actualMeasuredAnnularOmegaEndpoint_eq_clockwise
#print axioms actualMeasuredAnnularOmegaEndpoint_shrinking
end CannasHarness.Smooth.HW23ActualMeasuredAnnulusFlux
