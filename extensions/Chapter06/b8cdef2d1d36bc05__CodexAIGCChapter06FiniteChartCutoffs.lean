import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Actual finite chart cutoffs on a compact Hausdorff manifold

A chart bump is a smooth Euclidean squared-distance function
transported by a genuine finite-dimensional continuous linear
equivalence. Its compact support stays strictly within the chart
target, so pullback and zero extension are smooth on the original
manifold. Compactness selects finitely many cutoffs with strictly
positive denominator, without assuming a pre-existing partition.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch06FiniteChartCutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A native scalar bump with an actual compact support inside its
chosen Euclidean chart target. -/
structure ChartCutoff (U : Set E) (y : E) where
  K : Set E
  compact : IsCompact K
  inside : K ⊆ U
  β : E → ℝ
  smooth : ContDiff ℝ ∞ β
  nonneg : ∀ z, 0 ≤ β z
  atCenter : β y = 1
  zeroOutside : ∀ z ∉ K, β z = 0

/-- A chart-local compactly supported smooth bump at any point of
an arbitrary finite-dimensional real normed model. -/
theorem exists_chartCutoff [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {y : E} (hy : y ∈ U) : Nonempty (ChartCutoff U y) := by
  let n := Module.finrank ℝ E
  let C : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let O := C.symm ⁻¹' U
  have hO : IsOpen O := hU.preimage C.symm.continuous
  have hyO : C y ∈ O := by
    change C.symm (C y) ∈ U
    rwa [C.symm_apply_apply]
  obtain ⟨s,hs,hB⟩ := Metric.isOpen_iff.mp hO (C y) hyO
  let r := s/2
  have hr : 0 < r := half_pos hs
  let K := C.symm '' closedBall (C y) r
  have hK : K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact hB (closedBall_subset_ball (half_lt_self hs) hz)
  let a : E → ℝ := fun z => (r^2 - ‖C z - C y‖^2) / r^2
  let β : E → ℝ := Real.smoothTransition ∘ a
  have hC : ContDiff ℝ ∞ (fun z : E => C z - C y) :=
    C.toContinuousLinearMap.contDiff.sub contDiff_const
  have ha : ContDiff ℝ ∞ a := (contDiff_const.sub (hC.norm_sq ℝ)).div_const _
  refine ⟨⟨K,(isCompact_closedBall _ _).image C.symm.continuous,hK,β,
    Real.smoothTransition.contDiff.comp ha,fun z => Real.smoothTransition.nonneg _,
    ?_,?_⟩⟩
  · have hay : a y = 1 := by
      simp only [a,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
      exact div_self (pow_ne_zero _ hr.ne')
    simp only [β,Function.comp_apply,hay,Real.smoothTransition.one]
  · intro z hz
    have hB' : C z ∉ closedBall (C y) r := fun h => hz ⟨C z,h,C.symm_apply_apply z⟩
    have hN : r ≤ ‖C z-C y‖ := by
      have hD : ¬ dist (C z) (C y) ≤ r := hB'
      exact le_of_lt (lt_of_not_ge (dist_eq_norm (C z) (C y) ▸ hD))
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hN 2)) (sq_nonneg _))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)

abbrev CutoffAt (p : M) := ChartCutoff (chartAt E p).target (chartAt E p p)

/-- Chart cutoffs are pulled back to the actual manifold and set
zero outside the chart source. -/
def chartWeight (p : M) (C : CutoffAt (E := E) p) (x : M) : ℝ := by
  classical
  exact if x ∈ (chartAt E p).source then C.β (chartAt E p x) else 0

theorem chartWeight_eq {p x : M} (C : CutoffAt (E := E) p)
    (hx : x ∈ (chartAt E p).source) :
    chartWeight p C x = C.β (chartAt E p x) := by
  simp only [chartWeight,if_pos hx]

theorem chartWeight_nonneg (p : M) (C : CutoffAt (E := E) p) (x : M) :
    0 ≤ chartWeight p C x := by
  by_cases hx : x ∈ (chartAt E p).source
  · rw [chartWeight_eq C hx]
    exact C.nonneg _
  · simp only [chartWeight,if_neg hx,le_rfl]

theorem chartWeight_at_center (p : M) (C : CutoffAt (E := E) p) :
    chartWeight p C p = 1 :=
  (chartWeight_eq C (mem_chart_source E p)).trans C.atCenter

theorem chartWeight_zero_off_image (p : M) (C : CutoffAt (E := E) p) {x : M}
    (hx : x ∉ (chartAt E p).symm '' C.K) : chartWeight p C x = 0 := by
  by_cases he : x ∈ (chartAt E p).source
  · rw [chartWeight_eq C he]
    exact C.zeroOutside _ (fun h => hx ⟨chartAt E p x,h,(chartAt E p).left_inv he⟩)
  · simp only [chartWeight,if_neg he]

theorem chartWeight_image_compact (p : M) (C : CutoffAt (E := E) p) :
    IsCompact ((chartAt E p).symm '' C.K) :=
  C.compact.image_of_continuousOn ((chartAt E p).continuousOn_symm.mono C.inside)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem chartWeight_smooth (p : M) (C : CutoffAt (E := E) p) :
    ContMDiff IE 𝓘(ℝ,ℝ) ∞ (chartWeight p C) := by
  intro x
  let e := chartAt E p
  by_cases hx : x ∈ e.source
  · have he : ContMDiffAt IE IE ∞ e x :=
      (contMDiffOn_chart (I := IE) (x := p)).contMDiffAt (e.open_source.mem_nhds hx)
    have hβ : ContMDiffAt IE 𝓘(ℝ,ℝ) ∞ C.β (e x) :=
      C.smooth.contMDiff.contMDiffAt
    apply (hβ.comp x he).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with q hq
    exact chartWeight_eq C hq
  · have hK : IsClosed (e.symm '' C.K) := (chartWeight_image_compact p C).isClosed
    have hxK : x ∉ e.symm '' C.K := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_target (C.inside hz))
    apply ContMDiffAt.congr_of_eventuallyEq (f := fun _ : M => (0 : ℝ)) contMDiffAt_const
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with q hq
    exact chartWeight_zero_off_image p C hq

/-- Finitely many actual chart cutoffs whose sum is strictly positive
at every point of the compact original manifold. -/
theorem exists_finite_chart_cutoffs [FiniteDimensional ℝ E] [CompactSpace M] :
    ∃ (P : Finset M) (C : ∀ p : M, CutoffAt (E := E) p),
      ∀ x : M, 0 < ∑ p ∈ P, chartWeight p (C p) x := by
  classical
  let C (p : M) : CutoffAt (E := E) p :=
    Classical.choice (exists_chartCutoff (chartAt E p).open_target
      ((chartAt E p).map_source (mem_chart_source E p)))
  let O : M → Set M := fun p => {x | 0 < chartWeight p (C p) x}
  have hO (p : M) : IsOpen (O p) :=
    isOpen_Ioi.preimage (chartWeight_smooth p (C p)).continuous
  have hcover : univ ⊆ ⋃ p : M, O p := fun x _ =>
    mem_iUnion_of_mem x (by simp only [O,mem_setOf_eq,chartWeight_at_center,zero_lt_one])
  obtain ⟨P,hP⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  refine ⟨P,C,fun x => ?_⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hP (mem_univ x))
  exact Finset.sum_pos' (fun q _ => chartWeight_nonneg q (C q) x) ⟨p,hp,hx⟩

end CannasHarness.Smooth.Ch06FiniteChartCutoffs
