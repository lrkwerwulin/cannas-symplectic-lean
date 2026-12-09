import CannasHarness.CodexAIGCChapter30NativeUnitaryFixedPointLocalization

/-! Finite actual smooth scalar test functions separate tangent
vectors of a compact finite-dimensional boundaryless manifold. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter Metric
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]
  (P : FiniteChartCutoffs ι E M)

def nativeTestChartProduct (i : ι) (L : E →L[ℝ] ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ (chartAt E (P.center i)).source then P.weight i x * L (chartAt E (P.center i) x) else 0

theorem nativeTestChartProduct_in (i : ι) (L : E →L[ℝ] ℝ) {x : M}
    (hx : x ∈ (chartAt E (P.center i)).source) :
    nativeTestChartProduct P i L x = P.weight i x * L (chartAt E (P.center i) x) := by
  classical
  exact if_pos hx

theorem nativeTestChartProduct_zero_off (i : ι) (L : E →L[ℝ] ℝ) {x : M}
    (hx : x ∉ tsupport (P.weight i)) :
    nativeTestChartProduct P i L x = 0 := by
  classical
  by_cases hy : x ∈ (chartAt E (P.center i)).source
  · have h : P.weight i x = 0 := by
      by_contra H
      exact hx (subset_tsupport _ H)
    rw [nativeTestChartProduct_in P i L hy,h,zero_mul]
  · exact if_neg hy

def nativeTestDifferential (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem nativeTestChartProduct_smooth (i : ι) (L : E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (nativeTestChartProduct P i L) := by
  intro x
  let c := chartAt E (P.center i)
  by_cases hx : x ∈ c.source
  · have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c x :=
      (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := P.center i) x hx).contMDiffAt (c.open_source.mem_nhds hx)
    have hl := L.contDiff.contMDiff.contMDiffAt.comp x hc
    apply ((P.smooth i x).mul hl).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact nativeTestChartProduct_in P i L hy
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have h : x ∉ tsupport (P.weight i) := fun h => hx (P.subordinate i h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact nativeTestChartProduct_zero_off P i L hy

theorem nativeTestChartProduct_mfderiv (i : ι) (L : E →L[ℝ] ℝ)
    {x : M} (hx : x ∈ (chartAt E (P.center i)).source) (v : E) :
    nativeTestDifferential (nativeTestChartProduct P i L) x v =
      P.weight i x * L (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (P.center i)) x v) +
        L (chartAt E (P.center i) x) * nativeTestDifferential (P.weight i) x v := by
  let c := chartAt E (P.center i)
  have hEq : nativeTestChartProduct P i L =ᶠ[𝓝 x] P.weight i * (L ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact nativeTestChartProduct_in P i L hy
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c x :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := P.center i) x hx).contMDiffAt (c.open_source.mem_nhds hx)
  have hc := hs.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) L (c x) :=
    ((L.contDiff.contMDiff.contMDiffAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ L (c x))).mdifferentiableAt (by simp)
  have hlc := hl.comp x hc
  have hw : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (P.weight i) x :=
    (P.smooth i x).mdifferentiableAt (by simp)
  have hd := (hw.hasMFDerivAt.mul hlc.hasMFDerivAt).mfderiv
  have he := mfderiv_comp x hl hc
  have hL : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) L (c x) = L := by rw [mfderiv_eq_fderiv,L.fderiv]
  have HD := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  rw [hd,he,hL] at HD
  exact DFunLike.congr_fun HD v

variable [FiniteDimensional ℝ E]

/-- The actual list of scalar tests includes the partition weights and
weights times true linear coordinates in their respective charts. -/
def nativeFiniteScalarTest (b : Basis κ ℝ E) (j : ι ⊕ (ι × κ)) : M → ℝ :=
  match j with
  | Sum.inl i => P.weight i
  | Sum.inr (i,k) => nativeTestChartProduct P i (b.coord k).toContinuousLinearMap

theorem nativeFiniteScalarTest_smooth (b : Basis κ ℝ E) (j : ι ⊕ (ι × κ)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (nativeFiniteScalarTest P b j) := by
  cases j with
  | inl i => exact P.smooth i
  | inr j => exact nativeTestChartProduct_smooth P j.1 _

/-- Whenever the true chart cutoff family sums to one, the differentials
of its actual finite scalar tests separate every tangent vector. -/
theorem nativeFiniteScalarTest_differentials_separate (b : Basis κ ℝ E) {x : M} {v : E}
    (hv : ∀ j, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (nativeFiniteScalarTest P b j) x v = 0) :
    v = 0 := by
  classical
  have hp : ∃ i, P.weight i x ≠ 0 := by
    by_contra! H
    have z : (∑ i, P.weight i x) = 0 := Finset.sum_eq_zero fun i _ => H i
    rw [P.total] at z
    exact one_ne_zero z
  obtain ⟨i,hi⟩ := hp
  let c := chartAt E (P.center i)
  have hx : x ∈ c.source := P.subordinate i (subset_tsupport (P.weight i) hi)
  let y : E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x v
  have hw : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (P.weight i) x v = 0 := hv (Sum.inl i)
  have hcoord (k : κ) : b.repr y k = 0 := by
    have H := hv (Sum.inr (i,k))
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (nativeTestChartProduct P i (b.coord k).toContinuousLinearMap) x v = 0 at H
    change nativeTestDifferential (nativeTestChartProduct P i (b.coord k).toContinuousLinearMap) x v = 0 at H
    have hw' : nativeTestDifferential (P.weight i) x v = 0 := hw
    rw [nativeTestChartProduct_mfderiv P i _ hx v,hw',mul_zero,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hi
  have hz : y = 0 := b.repr.injective (Finsupp.ext fun k => by rw [hcoord,map_zero,Finsupp.zero_apply])
  have h := DFunLike.congr_fun (chart_inv_comp_deriv (P.center i) hx) v
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x)
  change D y = v at h
  rw [hz,D.map_zero] at h
  exact h.symm

end CannasHarness.Smooth.NativeCartanExcision
