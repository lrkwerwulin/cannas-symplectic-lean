import CannasHarness.HW23ActualPolarAnnulusSliceFTC
import CannasHarness.HW23ActualAnnulusMeshSwap

/-! Local endpoint-mesh Stokes on the true positive-radius HW23 polar
window, with the actual primitive and the true annular Ω coefficient.
No change to manifold integration, global patching or Stokes elsewhere. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokes
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarAnnulusSliceFTC
open CannasHarness.Smooth.HW23ActualAnnulusMeshSwap

private theorem endpointIntegral_eqOn {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (heq : EqOn f g (Icc a b)) :
    markedEndpointIntegral f a b = markedEndpointIntegral g a b := by
  have hb := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc a b) hf hg
    (a := a) (b := b) (C := 0) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ (fun u hu => by
      rw [heq (markedClockBetween_mapsTo (convex_Icc a b) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hu),
        sub_self,norm_zero])
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at hb
  exact hb

private theorem endpointIntegral_sub {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    markedEndpointIntegral (fun t => f t-g t) a b =
      markedEndpointIntegral f a b - markedEndpointIntegral g a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hF := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc a b) hf ha hb
  have hG := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc a b) hg ha hb
  have h := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc a b) (hf.sub hg) ha hb
  apply tendsto_nhds_unique h ((hF.sub hG).congr ?_)
  intro n
  rw [markedEndpointSum,markedEndpointSum,markedEndpointSum,← smul_sub,← marked_mesh_average_sub]
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "P" => (ℝ × ℝ)
local notation "vR" => ((1,0) : P)
local notation "vT" => ((0,1) : P)
local notation "T" => (2 * Real.pi)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "Y" => actualExcisionOrdinaryPolar p e
local notation "J" => actualExcisionNativePolar p e

/-- Actual signed endpoint integration of Ω on the genuine positive
annular parameter rectangle equals the outer positive primitive minus
the inner positive primitive. The angular seam term vanishes on the
actual native clock. Only this local endpoint-mesh model is asserted. -/
theorem actualPolarAnnulus_local_signedEndpointStokes
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hData : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      Y (s,t) ∈ (c).target ∧
      actualNativeRadianField (E := E) (J (s,t)) ≠ 0 ∧
      (∀ v : E, v ≠ 0 → 0 < G (J (s,t)) v v) ∧
      ContDiffAt ℝ 1 (ordinaryChartMetric p G) (Y (s,t)) ∧
      ContDiffAt ℝ 1 (fun y => μ ((c).symm y)) (Y (s,t)))
    (hHam : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T, ∀ v : E,
      fderiv ℝ (fun z => μ ((c).symm z)) (Y (s,t)) v =
        ordinaryChartMetric p Ω (Y (s,t)) (actualRadianChartField p (Y (s,t))) v) :
    let A := actualExcisionPolarMomentPrimitive p e G μ
    markedEndpointIntegral (fun s => markedEndpointIntegral
      (actualExcisionNativePolarCoefficient p e Ω s) 0 T) a b =
    markedEndpointIntegral (fun t => A (b,t) vT - A (a,t) vT) 0 T := by
  let A := actualExcisionPolarMomentPrimitive p e G μ
  let Dᵣ : P → ℝ := fun q => fderiv ℝ A q vR vT
  let Dₜ : P → ℝ := fun q => fderiv ℝ A q vT vR
  let W : P → ℝ := fun q => actualExcisionNativePolarCoefficient p e Ω q.1 q.2
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  have hCF (q : P) (hq : q ∈ Icc a b ×ˢ Icc 0 T) : ContDiffAt ℝ 1 A q := by
    obtain ⟨hY,hM,hP,hG,hμ⟩ := hData q.1 hq.1 q.2 hq.2
    exact actualExcisionPolarMomentPrimitive_contDiffAt_one p e hA G μ q hY hM hP hG hμ
  have h₁ : ContinuousOn Dᵣ (Icc a b ×ˢ Icc 0 T) := by
    intro q hq
    exact ((((hCF q hq).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have h₂ : ContinuousOn Dₜ (Icc a b ×ˢ Icc 0 T) := by
    intro q hq
    exact ((((hCF q hq).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hEq : EqOn W (fun q => Dᵣ q-Dₜ q) (Icc a b ×ˢ Icc 0 T) := by
    rintro ⟨s,t⟩ hq
    obtain ⟨hY,hM,hP,hG,hμ⟩ := hData s hq.1 t hq.2
    exact (actualExcisionPolarMomentPrimitive_signedDerivative p e hA G hInv μ Ω hSkew
      s t hY hM hP hG.differentiableAt_one hμ.differentiableAt_one (hHam s hq.1 t hq.2)).symm
  have hW : ContinuousOn W (Icc a b ×ˢ Icc 0 T) := (h₁.sub h₂).congr hEq
  obtain ⟨hSliceT,hSliceR⟩ := actualPolarAnnulus_signed_sliceFTC p e hA G μ a b ha hab.le hData
  let Iᵣ : ℝ → ℝ := fun s => markedEndpointIntegral (fun t => Dᵣ (s,t)) 0 T
  let Iω : ℝ → ℝ := fun s => markedEndpointIntegral (fun t => W (s,t)) 0 T
  have hl : EqOn Iω Iᵣ (Icc a b) := by
    intro s hs
    have hg : Continuous (fun t : ℝ => (s,t)) := continuous_const.prodMk continuous_id
    have maps : MapsTo (fun t : ℝ => (s,t)) (Icc 0 T) (Icc a b ×ˢ Icc 0 T) :=
      fun _ ht => ⟨hs,ht⟩
    have hWₛ := hW.comp hg.continuousOn maps
    have h₁ₛ := h₁.comp hg.continuousOn maps
    have h₂ₛ := h₂.comp hg.continuousOn maps
    have h := endpointIntegral_eqOn hT.le hWₛ (h₁ₛ.sub h₂ₛ) (fun t ht => hEq (maps ht))
    change Iω s = Iᵣ s
    have hZero : markedEndpointIntegral (Dₜ ∘ (fun t : ℝ => (s,t))) 0 T = 0 :=
      hSliceT s hs
    rw [endpointIntegral_sub hT.le h₁ₛ h₂ₛ,hZero,sub_zero] at h
    exact h
  let Iout : ℝ → ℝ := fun t => markedEndpointIntegral (fun s => Dᵣ (s,t)) a b
  have hDswap : ContinuousOn (fun q : P => Dᵣ (q.2,q.1)) (Icc 0 T ×ˢ Icc a b) :=
    h₁.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hq => ⟨hq.2,hq.1⟩)
  have hIω : ContinuousOn Iω (Icc a b) := markedRectangleInnerEndpoint_continuousOn hT W hW
  have hIᵣ : ContinuousOn Iᵣ (Icc a b) := markedRectangleInnerEndpoint_continuousOn hT Dᵣ h₁
  have hOut : ContinuousOn Iout (Icc 0 T) := markedRectangleInnerEndpoint_continuousOn hab
    (fun q : P => Dᵣ (q.2,q.1)) hDswap
  have hFinal : EqOn (fun t => A (b,t) vT-A (a,t) vT) Iout (Icc 0 T) :=
    fun t ht => (hSliceR t ht).symm
  change markedEndpointIntegral Iω a b =
    markedEndpointIntegral (fun t => A (b,t) vT - A (a,t) vT) 0 T
  exact (endpointIntegral_eqOn hab.le hIω hIᵣ hl).trans
    ((markedRectangleEndpointIntegral_swap hab hT Dᵣ h₁).trans
      (endpointIntegral_eqOn hT.le hOut (hOut.congr hFinal) (fun t ht => (hFinal ht).symm)))

#print axioms actualPolarAnnulus_local_signedEndpointStokes
end CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokes
