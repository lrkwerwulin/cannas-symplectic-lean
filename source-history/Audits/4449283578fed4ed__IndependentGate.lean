import CannasHarness.Chapter27ActualCompactRegularBandProduct
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27RegularBandProduct
open CannasHarness.Smooth.Ch27NativeCompactFlow

namespace IndependentCompactRegularBandGate
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
theorem original_native_flow_scalar (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (χ : ℝ → ℝ) (h : ∀ x : M, mfderiv IE IR f x (V.atPoint x) = χ (f x))
    (x : M) (t : ℝ) :
    HasMFDerivAt IR IR (fun s => f (P.eval (x,s))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (χ (f (P.eval (x,t))))) :=
  actual_native_scalar_trajectory_derivative (E := E) f hf χ V P h x t

theorem original_half_open_buffer_exact (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (χ : ℝ → ℝ) (c d : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ y ∈ Icc c d, χ y = 1)
    (h : ∀ x : M, mfderiv IE IR f x (V.atPoint x) = χ (f x))
    (x : M) (hx : f x ∈ Ioo c d) :
    ∀ t ∈ Ioo (c-f x) (d-f x), f (P.eval (x,t)) = f x+t :=
  actual_regular_readout_on_buffer (E := E) f hf χ hχ c d h1 V P h x hx

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

theorem actual_both_closed_edge_directions (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (hr : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    ∃ V : SmoothVectorField E M, ∃ P : ActualNativeCompleteFlow V,
      (∀ x, f x=a → f (P.eval (x,b-a))=b) ∧
      (∀ x, f x=b → f (P.eval (x,a-b))=a) := by
  obtain ⟨V,P,_hder,h⟩ := exists_actual_compact_regular_band_translation_flow (E := E) f hf a b hab hr
  refine ⟨V,P,?_,?_⟩
  · intro x hx
    have he : f x + (b-a) = b := by rw [hx]; ring
    exact (h x (hx.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab⟩)) _
      (he.symm ▸ (show b ∈ Icc a b from ⟨hab,le_rfl⟩))).trans he
  · intro x hx
    have he : f x + (a-b) = a := by rw [hx]; ring
    exact (h x (hx.symm ▸ (show b ∈ Icc a b from ⟨hab,le_rfl⟩)) _
      (he.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab⟩))).trans he

theorem actual_full_product_preserves_height (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (hr : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    ∃ H : ({x : M | f x=a} × Icc a b) ≃ₜ {x : M | f x ∈ Icc a b},
      ∀ z, f (H z).1 = z.2.1 := by
  obtain ⟨H,h,_⟩ := exists_actual_compact_regular_band_product (E := E) f hf a b hab hr
  exact ⟨H,h⟩

theorem actual_inverse_product_is_original_readout (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (hr : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    ∃ H : ({x : M | f x=a} × Icc a b) ≃ₜ {x : M | f x ∈ Icc a b},
      ∀ z, (H.symm z).2.1 = f z.1 := by
  obtain ⟨H,_,h⟩ := exists_actual_compact_regular_band_product (E := E) f hf a b hab hr
  exact ⟨H,h⟩

theorem actual_closed_band_fiber_time_inverse (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (hr : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) (c d : ℝ) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    ∃ V : SmoothVectorField E M, ∃ P : ActualNativeCompleteFlow V,
      ∃ H : {x : M | f x=c} ≃ₜ {x : M | f x=d},
        (∀ x, (H x).1 = P.eval (x.1,d-c)) ∧
        ∀ x, (H.symm x).1 = P.eval (x.1,c-d) :=
  exists_actual_compact_regular_band_level_homeomorph (E := E) f hf a b c d hab hc hd hr

theorem actual_edge_fibers_homeomorphic (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (hr : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    Nonempty ({x : M | f x=a} ≃ₜ {x : M | f x=b}) := by
  obtain ⟨_,_,H,_,_⟩ := exists_actual_compact_regular_band_level_homeomorph (E := E) f hf a b a b hab
    ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hr
  exact ⟨H⟩

theorem actual_regular_singleton_band (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (a : ℝ)
    (h : ∀ x : M, f x ∈ Icc a a → mfderiv IE IR f x ≠ 0) :
    ∃ H : ({x : M | f x=a} × Icc a a) ≃ₜ {x : M | f x ∈ Icc a a},
      (∀ z, f (H z).1 = z.2.1) ∧ ∀ z, (H.symm z).2.1 = f z.1 :=
  exists_actual_compact_regular_band_product (E := E) f hf a a le_rfl h

#print axioms original_native_flow_scalar
#print axioms original_half_open_buffer_exact
#print axioms actual_both_closed_edge_directions
#print axioms actual_full_product_preserves_height
#print axioms actual_inverse_product_is_original_readout
#print axioms actual_closed_band_fiber_time_inverse
#print axioms actual_edge_fibers_homeomorphic
#print axioms actual_regular_singleton_band
end IndependentCompactRegularBandGate
