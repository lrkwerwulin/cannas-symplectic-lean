import CannasHarness.HW23ActualExcisionOmegaMesh
import CannasHarness.HW23ActualAnnulusMeshSwap
import CannasHarness.Chapter30MarkedEndpointFTC
import Mathlib.Analysis.Normed.Group.Continuity

/-! Remove the shrinking positive-radius cap inside the exact same
local polar endpoint model. The area coefficient extends through the
collapsed radius zero; the primitive need not extend through it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarDiskPuncture
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualExcisionOmegaMesh
open CannasHarness.Smooth.HW23ActualAnnulusMeshSwap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "T" => (2 * Real.pi)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p

/-- The actual positive-angle integral of the verified native Ω
coefficient is continuous all the way through radius zero. -/
theorem actualPolarOmegaAngularEndpoint_continuous_through_zero
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target) (b : ℝ)
    (hP : ∀ r ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    ContinuousOn (fun r => markedEndpointIntegral
      (actualExcisionNativePolarCoefficient p e Ω r) 0 T) (Icc 0 b) := by
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  have hAll (r : ℝ) (hr : r ∈ Icc (0:ℝ) b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      ordinaryFixedPointChartCircle p e r t ∈ (c).target := by
    rcases eq_or_lt_of_le hr.1 with he|hr'
    · rw [← he,ordinaryFixedPointChartCircle,zero_smul,add_zero]
      exact mem_extChartAt_target p
    · exact hP r ⟨hr',hr.2⟩ t ht
  have hf := actualExcisionOmegaPolar_continuousOn p e Ω hSkew b hΩ hAll
  exact markedRectangleInnerEndpoint_continuousOn hT
    (fun q : ℝ × ℝ => actualExcisionNativePolarCoefficient p e Ω q.1 q.2) hf

/-- Exact radial additivity relates the same full local disk endpoint
integral to the smaller cap and the genuine positive annular mesh. -/
theorem actualPolarDiskEndpoint_eq_cap_add_annulus
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hP : ∀ r ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    actualExcisionOmegaPolarEndpointIntegral p e Ω b =
      actualExcisionOmegaPolarEndpointIntegral p e Ω a +
        markedEndpointIntegral (fun r => markedEndpointIntegral
          (actualExcisionNativePolarCoefficient p e Ω r) 0 T) a b := by
  have hF := actualPolarOmegaAngularEndpoint_continuous_through_zero p e Ω hSkew hΩ b hP
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) b := ⟨le_rfl,ha.trans hab⟩
  have h₁ : a ∈ Icc (0:ℝ) b := ⟨ha,hab⟩
  have h₂ : b ∈ Icc (0:ℝ) b := ⟨ha.trans hab,le_rfl⟩
  exact marked_endpoint_integral_add isCompact_Icc (convex_Icc 0 b) hF h₀ h₁ h₂

/-- The actually constructed closed-clock polar disk integral vanishes
as the positive radius goes to zero, by the already verified O(r²)
bound for the same signed mesh limit. -/
theorem actualPolarDiskEndpoint_tendsto_zero
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target) :
    Tendsto (actualExcisionOmegaPolarEndpointIntegral p e Ω)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
  obtain ⟨R,hR,hB⟩ := actualExcisionOmegaPolarEndpoint_tendsto_and_quadratic p e Ω hSkew hΩ 1 zero_lt_one
  let l := 𝓝[Ioi (0:ℝ)] 0
  let K := |Ω p (e.symm 1) (e.symm Complex.I)|+2
  have hp : ∀ᶠ a : ℝ in l, 0 < a := self_mem_nhdsWithin
  have hR' : ∀ᶠ a : ℝ in l, a < R := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  have hO : ∀ᶠ a : ℝ in l, ‖actualExcisionOmegaPolarEndpointIntegral p e Ω a‖ ≤ Real.pi*a^2*K := by
    filter_upwards [hp,hR'] with a ha haR
    rw [Real.norm_eq_abs]
    simpa only [mul_one,K] using (hB a ha haR).2.1
  have hi : Tendsto (fun a : ℝ => a) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp' : Tendsto (fun _ : ℝ => Real.pi) l (𝓝 Real.pi) := tendsto_const_nhds
  have hk : Tendsto (fun _ : ℝ => K) l (𝓝 K) := tendsto_const_nhds
  have hu : Tendsto (fun a : ℝ => Real.pi*a^2*K) l (𝓝 0) := by
    have h := (hp'.mul (hi.pow 2)).mul hk
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul] using h
  exact squeeze_zero_norm' hO hu

/-- The signed endpoint Ω integral over the punctured polar disk tends
to the same full local disk integral. This is exact radial additivity
and the vanishing native cap, not additive gluing of manifold areas. -/
theorem actualPolarPuncturedEndpoint_tendsto_disk
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target) (b : ℝ) (hb : 0 < b)
    (hP : ∀ r ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    Tendsto (fun a => markedEndpointIntegral (fun r => markedEndpointIntegral
        (actualExcisionNativePolarCoefficient p e Ω r) 0 T) a b)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (actualExcisionOmegaPolarEndpointIntegral p e Ω b)) := by
  let D := actualExcisionOmegaPolarEndpointIntegral p e Ω
  let l := 𝓝[Ioi (0:ℝ)] 0
  have hp : ∀ᶠ a : ℝ in l, 0 < a := self_mem_nhdsWithin
  have hB : ∀ᶠ a : ℝ in l, a < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  have he : (fun a => D b-D a) =ᶠ[l]
      (fun a => markedEndpointIntegral (fun r => markedEndpointIntegral
        (actualExcisionNativePolarCoefficient p e Ω r) 0 T) a b) := by
    filter_upwards [hp,hB] with a ha hab'
    have hAdd := actualPolarDiskEndpoint_eq_cap_add_annulus p e Ω hSkew hΩ a b ha.le hab'.le hP
    exact sub_eq_of_eq_add (hAdd.trans (add_comm _ _))
  have h0 := actualPolarDiskEndpoint_tendsto_zero p e Ω hSkew hΩ
  have hD : Tendsto (fun _ : ℝ => D b) l (𝓝 (D b)) := tendsto_const_nhds
  have h := (hD.sub h0).congr' he
  simpa only [sub_zero] using h

#print axioms actualPolarOmegaAngularEndpoint_continuous_through_zero
#print axioms actualPolarDiskEndpoint_eq_cap_add_annulus
#print axioms actualPolarDiskEndpoint_tendsto_zero
#print axioms actualPolarPuncturedEndpoint_tendsto_disk
end CannasHarness.Smooth.HW23ActualPolarDiskPuncture
