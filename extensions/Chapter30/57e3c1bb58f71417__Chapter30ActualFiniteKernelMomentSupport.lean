import CannasHarness.Chapter30ActualFiniteStockTorusKernel
import CannasHarness.Chapter30ActualAffineMomentMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual topological support and the sharp affine-support test for
finite ineffective kernels. No converse ambient AC or polynomial
formula is inferred just from affine support. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold MeasureTheory
namespace CannasHarness.Smooth.Ch30ActualAffineSupport

section GeneralSupport
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Use every literal open neighborhood, so the stated point set
is exactly the ordinary topological support. -/
theorem actual_pushforward_positive_neighborhood_iff_mem_closure_range
    (f : X → Y) (hf : Continuous f) (η : Measure X) [η.IsOpenPosMeasure] (a : Y) :
    (∀ U : Set Y, IsOpen U → a ∈ U → 0 < (Measure.map f η) U) ↔ a ∈ closure (range f) := by
  rw [mem_closure_iff]
  constructor
  · intro h U hU ha
    have hPos := h U hU ha
    rw [Measure.map_apply hf.measurable hU.measurableSet] at hPos
    obtain ⟨x,hx⟩ := ((hU.preimage hf).measure_pos_iff η).mp hPos
    exact ⟨f x,hx,mem_range_self x⟩
  · intro h U hU ha
    obtain ⟨_,hy,p,rfl⟩ := h U hU ha
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    exact (hU.preimage hf).measure_pos η ⟨p,hy⟩

/-- For a proper original map the entire support is the actual image,
not the affine hull or an unspecified closed subset. -/
theorem actual_proper_pushforward_positive_neighborhood_iff_mem_range
    (f : X → Y) (hf : IsProperMap f) (η : Measure X) [η.IsOpenPosMeasure] (a : Y) :
    (∀ U : Set Y, IsOpen U → a ∈ U → 0 < (Measure.map f η) U) ↔ a ∈ range f := by
  rw [actual_pushforward_positive_neighborhood_iff_mem_closure_range f hf.continuous η,
    hf.isClosed_range.closure_eq]

/-- An actual closed carrier of the entire pushforward contains the
whole actual image, and conversely. This need not hold for
measures that do not charge all nonempty open source sets. -/
theorem actual_pushforward_closed_carrier_iff_range_subset
    (f : X → Y) (hf : Continuous f) (η : Measure X) [η.IsOpenPosMeasure]
    (C : Set Y) (hC : IsClosed C) :
    (Measure.map f η) Cᶜ = 0 ↔ range f ⊆ C := by
  rw [Measure.map_apply hf.measurable hC.measurableSet.compl,
    (hC.isOpen_compl.preimage hf).measure_eq_zero_iff η]
  constructor
  · rintro h _ ⟨p,rfl⟩
    by_contra hp
    have ht : p ∈ f ⁻¹' Cᶜ := hp
    rw [h] at ht
    exact notMem_empty p ht
  · intro h
    exact Set.eq_empty_iff_forall_notMem.mpr (fun p hp => hp (h (mem_range_self p)))

end GeneralSupport

open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I → Circle)
local notation "D" => CircleProductModel I
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)
local instance finiteSupportStockAtlas : ChartedSpace (CircleProductModel I) (I → Circle) :=
  standardCircleProductChartedSpace I

theorem actual_stock_finite_kernel_iff_full_moment_affine_span
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ) :
    Finite (actualGlobalSmoothActionKernel ψ) ↔ actualMomentAffineSpan μ = ⊤ :=
  (actual_stock_finite_global_kernel_iff_zero_common_jet ψ).trans
    (actual_moment_full_affine_span_iff ψ w μ hμ).symm

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I →L[ℝ] ℝ)] [BorelSpace (CircleProductModel I →L[ℝ] ℝ)]

/-- An original compact torus kernel is finite exactly when no proper
affine subspace is a carrier of the actual whole moment pushforward
of a fully supported source. No chart for a reduction is assumed. -/
theorem actual_stock_finite_kernel_iff_no_proper_affine_measure_carrier
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) [η.IsOpenPosMeasure] :
    Finite (actualGlobalSmoothActionKernel ψ) ↔
      ∀ A : AffineSubspace ℝ TD, A ≠ ⊤ → 0 < (Measure.map μ η) (A : Set TD)ᶜ := by
  rw [actual_stock_finite_kernel_iff_full_moment_affine_span ψ w μ hμ]
  constructor
  · intro h A hA
    apply pos_iff_ne_zero.mpr
    intro h0
    have hSub := (actual_pushforward_closed_carrier_iff_range_subset μ hμ.smooth.continuous η
      (A : Set TD) (AffineSubspace.closed_of_finiteDimensional A)).mp h0
    have ha : actualMomentAffineSpan μ ≤ A := affineSpan_le.mpr hSub
    rw [h, top_le_iff] at ha
    exact hA ha
  · intro h
    by_contra hn
    exact (h (actualMomentAffineSpan μ) hn).ne'
      (actual_affine_moment_pushforward_complement_zero μ hμ.smooth.continuous η)

/-- Infinite global kernel forces the original full-dimensional DH
pushforward to be singular. The conclusion is about the same
original measure, with no quotient or lattice covolume substitution. -/
theorem actual_stock_infinite_kernel_moment_pushforward_singular
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (hInf : ¬Finite (actualGlobalSmoothActionKernel ψ)) :
    Measure.map μ η ⟂ₘ lam :=
  actual_hamiltonian_moment_pushforward_singular_of_invisible ψ w μ hμ η lam
    (fun h => hInf ((actual_stock_finite_global_kernel_iff_zero_common_jet ψ).mpr h))

/-- For the printed ambient-density claim a finite global kernel is
necessary (not a proof of sufficiency). A source need only be nonzero
for this direction, not fully supported. -/
theorem actual_stock_ambient_ac_requires_finite_kernel
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (hη : η ≠ 0) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (hAC : Measure.map μ η ≪ lam) :
    Finite (actualGlobalSmoothActionKernel ψ) :=
  (actual_stock_finite_global_kernel_iff_zero_common_jet ψ).mpr
    (actual_hamiltonian_ambient_ac_requires_infinitesimal_effectivity ψ w μ hμ η hη lam hAC)

#print axioms actual_pushforward_positive_neighborhood_iff_mem_closure_range
#print axioms actual_proper_pushforward_positive_neighborhood_iff_mem_range
#print axioms actual_pushforward_closed_carrier_iff_range_subset
#print axioms actual_stock_finite_kernel_iff_full_moment_affine_span
#print axioms actual_stock_finite_kernel_iff_no_proper_affine_measure_carrier
#print axioms actual_stock_infinite_kernel_moment_pushforward_singular
#print axioms actual_stock_ambient_ac_requires_finite_kernel
end CannasHarness.Smooth.Ch30ActualAffineSupport
