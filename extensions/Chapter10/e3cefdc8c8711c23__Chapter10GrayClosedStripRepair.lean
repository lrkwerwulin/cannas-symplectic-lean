import CannasHarness.Chapter10GrayNativeAtlasRepair
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! NEW narrow reconstruction: adapts and rechecks the available archived
Gray coordinate proofs against independently re-proved missing providers.
The historical source remains unchanged; this is a new module and does not
assert recovery of the missing Contact Darboux or Picard source files. -/

/-!
# Native closed-strip calculus for Gray's stability theorem

The frozen book hypotheses give smoothness on [0,1] × chart target,
not on a propagated open time interval. The derivatives below are
the genuine within derivatives including the endpoints (uniqueness
on the closed strip is established, not assumed). They agree with
the intrinsic time derivative and spatial exterior derivative in
every atlas chart.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayClosedStripRepair

open Ch10GrayRankOneSolver
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev I := timeInterval

theorem uniqueDiffOn_timeInterval : UniqueDiffOn ℝ I :=
  uniqueDiffOn_Icc_zero_one

theorem uniqueDiffOn_strip {U : Set E} (hU : IsOpen U) : UniqueDiffOn ℝ (I ×ˢ U) :=
  uniqueDiffOn_timeInterval.prod hU.uniqueDiffOn

/-- The actual joint derivative restricted to spatial directions. -/
def stripSpatial (U : Set E) (a : ℝ × E → Dual E) (z : ℝ × E) : CovariantPairing E :=
  (fderivWithin ℝ a (I ×ˢ U) z).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The actual joint derivative on the unit time tangent. -/
def stripTime (U : Set E) (a : ℝ × E → Dual E) (z : ℝ × E) : Dual E :=
  fderivWithin ℝ a (I ×ˢ U) z (1,0)

def stripExterior (U : Set E) (a : ℝ × E → Dual E) (z : ℝ × E) :
    CovariantPairing E :=
  stripSpatial U a z - (stripSpatial U a z).flip

theorem stripSpatial_eq_fderiv {U : Set E} (hU : IsOpen U) (a : ℝ × E → Dual E)
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {y : E} (hy : y ∈ U) :
    stripSpatial U a (t,y) = fderiv ℝ (fun q ↦ a (t,q)) y := by
  have hD := (ha.differentiableOn (by simp) (t,y) ⟨ht,hy⟩).hasFDerivWithinAt
  have hnear : ∀ᶠ q : E in 𝓝 y, (t,q) ∈ I ×ˢ U :=
    (show ∀ᶠ q : E in 𝓝 y, q ∈ U from hU.mem_nhds hy).mono fun _ hq ↦ ⟨ht,hq⟩
  exact (hD.comp_hasFDerivAt y (hasFDerivAt_prodMk_right t y) hnear).fderiv.symm

theorem stripExterior_eq_slice {U : Set E} (hU : IsOpen U) (a : ℝ × E → Dual E)
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {y : E} (hy : y ∈ U) :
    stripExterior U a (t,y) = dCoordinate (fun q ↦ a (t,q)) y := by
  rw [stripExterior,stripSpatial_eq_fderiv hU a ha ht hy,dCoordinate]

theorem stripTime_eq_partial {U : Set E} (a : ℝ × E → Dual E)
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {y : E} (hy : y ∈ U) :
    stripTime U a (t,y) = fderivWithin ℝ (fun s ↦ a (s,y)) I t 1 := by
  have hD := (ha.differentiableOn (by simp) (t,y) ⟨ht,hy⟩).hasFDerivWithinAt
  have hto : MapsTo (fun s : ℝ ↦ (s,y)) I (I ×ˢ U) := fun _ hs ↦ ⟨hs,hy⟩
  have h := (hD.comp t (hasFDerivAt_prodMk_left t y).hasFDerivWithinAt hto).fderivWithin
    (uniqueDiffOn_timeInterval t ht)
  exact (congrArg (fun D : ℝ →L[ℝ] Dual E ↦ D 1) h).symm

theorem stripTime_contDiffOn {U : Set E} (hU : IsOpen U) (a : ℝ × E → Dual E)
    (ha : ContDiffOn ℝ ∞ a (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (stripTime U a) (I ×ˢ U) :=
  (ha.fderivWithin (uniqueDiffOn_strip hU) (by simp)).clm_apply (contDiffOn_const (c := (1,0)))

theorem stripExterior_contDiffOn [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    (a : ℝ × E → Dual E) (ha : ContDiffOn ℝ ∞ a (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (stripExterior U a) (I ×ˢ U) := by
  have hS : ContDiffOn ℝ ∞ (stripSpatial U a) (I ×ˢ U) :=
    (ha.fderivWithin (uniqueDiffOn_strip hU) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  have hf : ContDiff ℝ ∞ (fun L : CovariantPairing E ↦ L.flip) := by
    apply contDiff_clm_apply_iff.mpr
    intro u
    apply contDiff_clm_apply_iff.mpr
    intro v
    have hv : ContDiff ℝ ∞ (fun L : CovariantPairing E ↦ L v) :=
      (contDiff_id : ContDiff ℝ ∞ (id : CovariantPairing E → CovariantPairing E)).clm_apply
        (contDiff_const (c := v))
    exact hv.clm_apply (contDiff_const (c := u))
  exact hS.sub (hf.comp_contDiffOn hS)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The same time-indexed form in a fixed spatial chart, as a
jointly smooth field of real covectors. -/
def familyChartCovector (α : ℝ → Form E M 1) (p : M) (z : ℝ × E) : Dual E :=
  chartCovector (α z.1) p z.2

theorem familyChartCovector_contDiffOn (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α I) (p : M) :
    ContDiffOn ℝ ∞ (familyChartCovector α p) (I ×ˢ (chartAt E p).target) :=
  (unbundleOne (E := E)).contDiff.comp_contDiffOn (hα p)

/-- Intrinsic time derivative of the covector on the same fixed
tangent fibre at x. The closed time derivative is uniquely fixed
also at 0 and 1. -/
def nativeTimeCovector (α : ℝ → Form E M 1) (t : ℝ) (x : M) : Dual E :=
  fderivWithin ℝ (fun s ↦ nativeCovector (α s) x) I t 1

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem nativeCovector_time_contDiffOn (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α I) (x : M) :
    ContDiffOn ℝ ∞ (fun t ↦ nativeCovector (α t) x) I := by
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source E x)
  have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ (t,y)) := contDiff_id.prodMk contDiff_const
  have h := (familyChartCovector_contDiffOn α hα x).comp hg.contDiffOn
    (fun _ ht ↦ ⟨ht,hy⟩)
  refine h.congr ?_
  intro t _
  apply ContinuousLinearMap.ext
  intro v
  rw [nativeCovector_eval]
  exact (chartCovector_eval_base (α t) x v).symm

/-- A fixed native change of chart acts on the actual time derivative
by precomposition with the true derivative of its inverse. -/
theorem familyChartTime_eq_native (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α I) (p : M)
    {t : ℝ} (ht : t ∈ I) {y : E} (hy : y ∈ (chartAt E p).target) :
    stripTime (chartAt E p).target (familyChartCovector α p) (t,y) =
      (nativeTimeCovector α t ((chartAt E p).symm y)).comp (chartInverseDerivative p y) := by
  let x := (chartAt E p).symm y
  let B := chartInverseDerivative p y
  let K : Dual E →L[ℝ] Dual E := (ContinuousLinearMap.compL ℝ E E ℝ).flip B
  have he : (fun s ↦ familyChartCovector α p (s,y)) = fun s ↦ K (nativeCovector (α s) x) := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    change chartCovector (α s) p y v = nativeCovector (α s) x (B v)
    rw [chartCovector_eval,nativeCovector_eval]
  have hD := ((nativeCovector_time_contDiffOn α hα x).differentiableOn (by simp) t ht).hasFDerivWithinAt
  have h := (K.hasFDerivAt.comp_hasFDerivWithinAt t hD).fderivWithin (uniqueDiffOn_timeInterval t ht)
  change fderivWithin ℝ (fun s ↦ K (nativeCovector (α s) x)) I t = _ at h
  rw [stripTime_eq_partial _ (familyChartCovector_contDiffOn α hα p) ht hy,he,h]
  rfl

/-- Agreement with the actual manifold exterior derivative in every
native chart and on the entire closed contact family. -/
theorem familyChartExterior_eq_native (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α I) (p : M)
    {t : ℝ} (ht : t ∈ I) (hs : (α t).IsSmooth)
    {y : E} (hy : y ∈ (chartAt E p).target) (u v : E) :
    stripExterior (chartAt E p).target (familyChartCovector α p) (t,y) u v =
      Form.eval₂ (α t).exteriorDerivative ((chartAt E p).symm y)
        (chartInverseDerivative p y u) (chartInverseDerivative p y v) := by
  rw [stripExterior_eq_slice (chartAt E p).open_target _ (familyChartCovector_contDiffOn α hα p) ht hy]
  exact chartExterior_eval (α t) hs p hy u v

end CannasHarness.Smooth.Ch10GrayClosedStripRepair
