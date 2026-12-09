import CannasHarness.NativeFixedPointConvexHull

noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch28NativeVertexFiberGerm

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentDirectionCoordinates

section Momentum
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- At a maximum of a genuinely dense torus component, every maximizing
point, not only some maximizing point, is fixed by the whole action. -/
theorem dense_direction_maximum_is_fixed (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      ∀ X : TorusVector n, DenseRange (periodOneTorusOneParameter X) →
      ∀ p : M, (∀ q : M, μ q X ≤ μ p X) →
      ∀ g : PeriodOneGroup n, ψ.action g p = p := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X hX p hp
  let H : M → ℝ := fun q ↦ μ q X
  let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := ev.contDiff.contMDiff.comp hm.smooth
  let κ := chartAt E p
  let h : E → ℝ := H ∘ κ.symm
  have hcenter : h (κ p) = H p := congrArg H (κ.left_inv (mem_chart_source E p))
  have hmax : IsLocalMax h (κ p) :=
    Filter.Eventually.of_forall fun a ↦ (hp (κ.symm a)).trans_eq hcenter.symm
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p
  have hder : HasFDerivAt h L (κ p) :=
    hasFDerivAt_in_chart_of_mdifferentiable (hH.mdifferentiableAt (by simp))
  have hz : L = 0 := hmax.hasFDerivAt_eq_zero hder
  have hfix := (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).1 hz
  rw [hX.closure_eq] at hfix
  exact fun g ↦ hfix g (mem_univ g)

/-- The whole fiber over a maximum value of a dense component is fixed. -/
theorem dense_direction_maximum_fiber_fixed (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      ∀ X : TorusVector n, DenseRange (periodOneTorusOneParameter X) →
      ∀ v : TorusVector n →L[ℝ] ℝ, (∀ q : M, μ q X ≤ v X) →
      ∀ p : M, μ p = v → ∀ g : PeriodOneGroup n, ψ.action g p = p := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X hX v hv p he
  refine dense_direction_maximum_is_fixed n ψ w μ hm X hX p ?_
  intro q
  rw [he]
  exact hv q
end Momentum

/-- A singleton fiber of a continuous map from a compact space sees the same
local image germ through any open neighborhood of the fiber point. -/
theorem image_germ_eq_of_singleton_fiber {M Y : Type*} [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace Y] [T2Space Y]
    (f : M → Y) (hf : Continuous f) (p : M) {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U) (hSing : ∀ q : M, f q = f p → q = p) :
    range f =ᶠ[𝓝 (f p)] f '' U := by
  have hclosed : IsClosed (f '' Uᶜ) :=
    (hU.isClosed_compl.isCompact.image hf).isClosed
  have hnot : f p ∉ f '' Uᶜ := by
    rintro ⟨q,hq,he⟩
    exact hq (hSing q he ▸ hp)
  have hnh : (f '' Uᶜ)ᶜ ∈ 𝓝 (f p) := hclosed.isOpen_compl.mem_nhds hnot
  filter_upwards [hnh] with y hy
  apply propext
  constructor
  · rintro ⟨q,rfl⟩
    by_cases hq : q ∈ U
    · exact ⟨q,hq,rfl⟩
    · exact (hy ⟨q,hq,rfl⟩).elim
  · rintro ⟨q,_,rfl⟩
    exact mem_range_self q

end CannasHarness.Smooth.Ch28NativeVertexFiberGerm
