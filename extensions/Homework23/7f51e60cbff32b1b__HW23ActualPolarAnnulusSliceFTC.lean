import CannasHarness.HW23ActualPolarMomentPrimitive
import CannasHarness.Chapter30MarkedEndpointFTC

/-! The positive annular strip, with true radial and angular slices of
the same negative-moment primitive. Endpoint FTC kills the actual
angular seam and supplies the actual radial boundary difference.
There is no interchange of the two integrations in this file. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarAnnulusSliceFTC
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive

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

/-- Actual endpoint FTC on the two coordinate slices of the original
polar annulus. On the same certified real strip, the angular derivative
of the radial primitive integrates to zero and the radial derivative of
the angular primitive integrates to the true outer-minus-inner data. -/
theorem actualPolarAnnulus_signed_sliceFTC
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (a b : ℝ) (_ha : 0 < a) (hab : a ≤ b)
    (hData : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      Y (s,t) ∈ (c).target ∧
      actualNativeRadianField (E := E) (J (s,t)) ≠ 0 ∧
      (∀ v : E, v ≠ 0 → 0 < G (J (s,t)) v v) ∧
      ContDiffAt ℝ 1 (ordinaryChartMetric p G) (Y (s,t)) ∧
      ContDiffAt ℝ 1 (fun y => μ ((c).symm y)) (Y (s,t))) :
    let A := actualExcisionPolarMomentPrimitive p e G μ
    (∀ s ∈ Icc a b,
      markedEndpointIntegral (fun t : ℝ => fderiv ℝ A (s,t) vT vR) 0 T = 0) ∧
    (∀ t ∈ Icc (0:ℝ) T,
      markedEndpointIntegral (fun s : ℝ => fderiv ℝ A (s,t) vR vT) a b =
        A (b,t) vT - A (a,t) vT) := by
  let A := actualExcisionPolarMomentPrimitive p e G μ
  have hT : 0 ≤ T := (mul_pos (by norm_num) Real.pi_pos).le
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,hT⟩
  have h₁ : T ∈ Icc (0:ℝ) T := ⟨hT,le_rfl⟩
  have hC (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      ContDiffAt ℝ 1 A (s,t) := by
    obtain ⟨hq,hMove,hPos,hG,hμ⟩ := hData s hs t ht
    exact actualExcisionPolarMomentPrimitive_contDiffAt_one p e hA G μ (s,t) hq hMove hPos hG hμ
  constructor
  · intro s hs
    let f : ℝ → ℝ := fun t => fderiv ℝ A (s,t) vT vR
    let γ : ℝ → ℝ := fun t => A (s,t) vR
    have hf : ContinuousOn f (Icc (0:ℝ) T) := by
      intro t ht
      have hArg : ContinuousAt (fun u : ℝ => (s,u)) t :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hc := ((hC s hs t ht).continuousAt_fderiv one_ne_zero).comp_of_eq hArg rfl
      exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
    have hγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
        HasDerivWithinAt γ (f t) (Icc (0:ℝ) T) t := by
      have ht' : HasDerivAt (fun x : ℝ => (s,x)) vT t :=
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s t).hasDerivAt
      have hd := ((hC s hs t ht).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t ht')
      exact ((ContinuousLinearMap.apply ℝ ℝ vR).hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt
    have hEq := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc
      (convex_Icc (0:ℝ) T) hf hγ h₀ h₁
    have hSeam := actualExcisionPolarMomentPrimitive_radial_seam p e G μ s
      (hData s hs 0 h₀).1 (hData s hs T h₁).1
    change _ = 0
    exact hEq.trans (sub_eq_zero.mpr hSeam)
  · intro t ht
    let f : ℝ → ℝ := fun s => fderiv ℝ A (s,t) vR vT
    let γ : ℝ → ℝ := fun s => A (s,t) vT
    have hf : ContinuousOn f (Icc a b) := by
      intro s hs
      have hArg : ContinuousAt (fun u : ℝ => (u,t)) s :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hc := ((hC s hs t ht).continuousAt_fderiv one_ne_zero).comp_of_eq hArg rfl
      exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
    have hγ (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt γ (f s) (Icc a b) s := by
      have hs' : HasDerivAt (fun x : ℝ => (x,t)) vR s :=
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) s t).hasDerivAt
      have hd := ((hC s hs t ht).differentiableAt_one.hasFDerivAt.comp_hasDerivAt s hs')
      exact ((ContinuousLinearMap.apply ℝ ℝ vT).hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt
    exact marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc
      (convex_Icc a b) hf hγ ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩

#print axioms actualPolarAnnulus_signed_sliceFTC
end CannasHarness.Smooth.HW23ActualPolarAnnulusSliceFTC
