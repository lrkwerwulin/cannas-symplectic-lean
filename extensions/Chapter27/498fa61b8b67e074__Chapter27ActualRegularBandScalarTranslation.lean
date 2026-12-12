import CannasHarness.Chapter27ActualRegularBandCutoffLift
import CannasHarness.Chapter27ActualNativeCompactCompleteFlow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27RegularBandProduct
open Ch27RegularBandLift Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual scalar original derivative along the genuine native complete
flow, by real manifold chain rule and exact ORIGINAL normalization. -/
theorem actual_native_scalar_trajectory_derivative (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (χ : ℝ → ℝ) (V : SmoothVectorField E M)
    (P : ActualNativeCompleteFlow V)
    (hV : ∀ x : M, scalarNativeDifferential (E := E) f x (V.atPoint x) = χ (f x))
    (x : M) (t : ℝ) :
    HasMFDerivAt IR IR (fun s => f (P.eval (x,s))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (χ (f (P.eval (x,t))))) := by
  let y := P.eval (x,t)
  have hfd := (hf.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
  apply (hfd.comp t (P.derivative x t)).congr_mfderiv
  change (scalarNativeDifferential (E := E) f y) ∘L
    ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint y)) = ((1 : ℝ →L[ℝ] ℝ).smulRight (χ (f y)))
  simp only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.comp_toSpanSingleton,hV]

/-- On the whole permitted open buffered clock interval, the true scalar
trajectory equals the translated initial value. It is not just a
derivative identity conditional on a supplied 'stays in band' claim.
Both functions solve the same real C¹ autonomous scalar ODE; uniqueness
from time zero proves the actual stays/translation conclusion. -/
theorem actual_regular_readout_on_buffer (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a b : ℝ) (hχ1 : ∀ u ∈ Icc a b, χ u = 1)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (hV : ∀ x : M, scalarNativeDifferential (E := E) f x (V.atPoint x) = χ (f x))
    (x : M) (hx : f x ∈ Ioo a b) :
    EqOn (fun s => f (P.eval (x,s))) (fun s => f x+s) (Ioo (a-f x) (b-f x)) := by
  let v : (u : ℝ) → TangentSpace IR u := fun u => χ u
  have hv : ContMDiff IR (IR).tangent 1
      (fun u => (⟨u,v u⟩ : TangentBundle IR ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (hχ.of_le (by simp))
  have hz : (0 : ℝ) ∈ Ioo (a-f x) (b-f x) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hg : IsMIntegralCurveOn (I := IR) (fun s => f (P.eval (x,s))) v (Ioo (a-f x) (b-f x)) :=
    fun t _ => (actual_native_scalar_trajectory_derivative f hf χ V P hV x t).hasMFDerivWithinAt
  have hh : IsMIntegralCurveOn (I := IR) (fun s => f x+s) v (Ioo (a-f x) (b-f x)) := by
    intro t ht
    have hone : χ (f x+t) = 1 := hχ1 _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change HasMFDerivWithinAt IR IR (fun s => f x+s) (Ioo (a-f x) (b-f x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (χ (f x+t)))
    rw [hone,hasMFDerivWithinAt_iff_hasFDerivWithinAt]
    change HasFDerivWithinAt (fun s : ℝ => f x+s) ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ))
      (Ioo (a-f x) (b-f x)) t
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact ((hasDerivAt_id t).const_add (f x)).hasDerivWithinAt.hasFDerivWithinAt
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hz hv hg hh (by rw [P.zero,add_zero])

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Actual all-time native normalized field and flow with literal
translation whenever initial and intended final values are in the
original ordinary CLOSED regular band, including both endpoints. -/
theorem exists_actual_compact_regular_band_translation_flow (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b : ℝ) (hab : a ≤ b)
    (hreg : ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x ≠ 0) :
    ∃ V : SmoothVectorField E M, ∃ P : ActualNativeCompleteFlow V,
      (∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x (V.atPoint x) = 1) ∧
      ∀ x : M, f x ∈ Icc a b → ∀ t : ℝ, f x+t ∈ Icc a b →
        f (P.eval (x,t)) = f x+t := by
  obtain ⟨e,he,χ,hχ,h1,_h0,_h01,V,hV,_hV0,hV1⟩ :=
    exists_actual_normalized_regular_band_field f hf a b hab hreg
  obtain ⟨P⟩ := exists_actual_native_compact_complete_flow V
  refine ⟨V,P,hV1,?_⟩
  intro x hx t ht
  have hinner : f x ∈ Ioo (a-e) (b+e) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have htime : t ∈ Ioo (a-e-f x) (b+e-f x) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact actual_regular_readout_on_buffer f hf χ hχ (a-e) (b+e) h1 V P hV x hinner htime

#print axioms actual_native_scalar_trajectory_derivative
#print axioms actual_regular_readout_on_buffer
#print axioms exists_actual_compact_regular_band_translation_flow
end CannasHarness.Smooth.Ch27RegularBandProduct
