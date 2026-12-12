import CannasHarness.Chapter27ActualRegularBandCutoffLift
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Function Topology Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27RegularBandLift

namespace IndependentRegularBandGate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] in
theorem original_native_differential (f : M → ℝ) (x : M) :
    scalarNativeDifferential (E := E) f x = mfderiv IE IR f x := rfl

theorem realize_actual_tangent (p : M) (v : TangentSpace IE p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ W : (x : M) → TangentSpace IE x,
      W p = v ∧ ContMDiffOn IE (IE).tangent ∞ (fun x => (⟨x,W x⟩ : TangentBundle IE M)) U := by
  obtain ⟨U,hU,hp,W,hv,hW⟩ := exists_actual_local_tangent_section p v
  exact ⟨U,hU,hp,W,hv,hW⟩

theorem original_regular_set_open (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) :
    IsOpen {x : M | mfderiv IE IR f x ≠ 0} :=
  actual_scalar_regular_points_open f hf

theorem actual_global_lift_zero_and_exact [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (f rhs : M → ℝ) (hf : ContMDiff IE IR ∞ f) (hrhs : ContMDiff IE IR ∞ rhs)
    (h : tsupport rhs ⊆ {x : M | mfderiv IE IR f x ≠ 0}) :
    ∃ V : SmoothVectorField E M,
      (∀ x : M, mfderiv IE IR f x (V.atPoint x) = rhs x)
      ∧ ∀ x : M, rhs x = 0 → V.atPoint x = 0 :=
  exists_actual_scalar_native_lift f rhs hf hrhs h

theorem actual_global_derivative_support [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (f rhs : M → ℝ) (hf : ContMDiff IE IR ∞ f) (hrhs : ContMDiff IE IR ∞ rhs)
    (h : tsupport rhs ⊆ {x : M | mfderiv IE IR f x ≠ 0}) :
    ∃ V : SmoothVectorField E M,
      (∀ x : M, mfderiv IE IR f x (V.atPoint x) = rhs x)
      ∧ (∀ x : M, x ∉ tsupport rhs → V.atPoint x = 0)
      ∧ ∀ x : M, mfderiv IE IR f x = 0 → V.atPoint x = 0 := by
  obtain ⟨V,hV,h0⟩ := exists_actual_scalar_native_lift f rhs hf hrhs h
  refine ⟨V,hV,fun x hx => h0 x (notMem_support.mp fun hs => hx (subset_closure hs)),?_⟩
  intro x hx
  apply h0
  rw [← hV x]
  change mfderiv IE IR f x (V.atPoint x) = 0
  rw [hx]
  exact zero_apply _

theorem compact_band_larger_closed [CompactSpace M] (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (h : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    ∃ e > 0, ∀ x : M, f x ∈ Icc (a-2*e) (b+2*e) → mfderiv IE IR f x ≠ 0 :=
  exists_actual_closed_regular_buffer f hf a b hab h

theorem true_real_cutoff_buffered_endpoints (a b e : ℝ) (hab : a ≤ b) (he : 0 < e) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ (a-e)=1 ∧ χ (b+e)=1
      ∧ χ (a-2*e)=0 ∧ χ (b+2*e)=0 ∧ ∀ t : ℝ, χ t ∈ Icc 0 1 := by
  obtain ⟨χ,hχ,h1,h0,h01⟩ := exists_actual_real_band_cutoff a b e he
  refine ⟨χ,hχ,h1 _ ⟨le_rfl,by linarith⟩,h1 _ ⟨by linarith,le_rfl⟩,?_,?_,h01⟩
  · exact h0 _ (fun ht => (lt_irrefl _ ht.1))
  · exact h0 _ (fun ht => (lt_irrefl _ ht.2))

theorem true_normalized_native_field_original_and_buffer [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a b : ℝ) (hab : a ≤ b) (h : ∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x ≠ 0) :
    ∃ e > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ V : SmoothVectorField E M,
      (∀ x : M, mfderiv IE IR f x (V.atPoint x) = χ (f x)) ∧
      (∀ x : M, f x ∈ Icc (a-e) (b+e) → mfderiv IE IR f x (V.atPoint x) = (1 : ℝ)) ∧
      (∀ x : M, f x ∉ Ioo (a-2*e) (b+2*e) → V.atPoint x = 0) ∧
      (∀ x : M, f x ∈ Icc a b → mfderiv IE IR f x (V.atPoint x) = (1 : ℝ)) := by
  obtain ⟨e,he,χ,hχ,h1,h0,_h01,V,hV,hV0,hV1⟩ :=
    exists_actual_normalized_regular_band_field f hf a b hab h
  exact ⟨e,he,χ,hχ,V,hV,(fun x hx => (hV x).trans (h1 _ hx)),fun x hx => hV0 x (h0 _ hx),hV1⟩

#print axioms original_native_differential
#print axioms realize_actual_tangent
#print axioms original_regular_set_open
#print axioms actual_global_lift_zero_and_exact
#print axioms actual_global_derivative_support
#print axioms compact_band_larger_closed
#print axioms true_real_cutoff_buffered_endpoints
#print axioms true_normalized_native_field_original_and_buffer
end IndependentRegularBandGate
