import CannasHarness.CodexAIGCChapter30NativeActualHaarChartDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units

/-! An actual smooth equivariant local chart around a fixed point.
The inverse function theorem is applied to the genuine Haar average,
then the constructed source is shrunk by the compact invariant core. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Function
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A genuine local diffeomorphism to the linear tangent representation,
with both the point and equivariance referring to the actual action. -/
structure NativeFixedPointEquivariantChart (a : NativeCircleAction E M) (p : M) where
  chart : OpenPartialHomeomorph M E
  center_mem : p ∈ chart.source
  center_zero : chart p = 0
  stable_source : ∀ (g : Circle) (x : M), x ∈ chart.source → a.act g x ∈ chart.source
  equivariant : ∀ (g : Circle) (x : M), x ∈ chart.source →
    chart (a.act g x) = a.translateD g p (chart x)
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ chart chart.source
  smooth_inv : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ chart.symm chart.target
  derivative : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) chart p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E

theorem NativeFixedPointEquivariantChart.stable_target {a : NativeCircleAction E M} {p : M}
    (c : NativeFixedPointEquivariantChart a p) (g : Circle) {y : E} (hy : y ∈ c.chart.target) :
    a.translateD g p y ∈ c.chart.target := by
  let x := c.chart.symm y
  have hx : x ∈ c.chart.source := c.chart.map_target hy
  have hxy : c.chart x = y := c.chart.right_inv hy
  rw [← hxy, ← c.equivariant g x hx]
  exact c.chart.map_source (c.stable_source g x hx)

theorem NativeFixedPointEquivariantChart.inverse_equivariant {a : NativeCircleAction E M} {p : M}
    (c : NativeFixedPointEquivariantChart a p) (g : Circle) {y : E} (hy : y ∈ c.chart.target) :
    c.chart.symm (a.translateD g p y) = a.act g (c.chart.symm y) := by
  let x := c.chart.symm y
  have hx : x ∈ c.chart.source := c.chart.map_target hy
  have hxy : c.chart x = y := c.chart.right_inv hy
  calc
    c.chart.symm (a.translateD g p y) =
        c.chart.symm (c.chart (a.act g x)) := by rw [c.equivariant g x hx,hxy]
    _ = _ := c.chart.left_inv (c.stable_source g x hx)

theorem NativeFixedPointEquivariantChart.zero_mem_target {a : NativeCircleAction E M} {p : M}
    (c : NativeFixedPointEquivariantChart a p) : (0 : E) ∈ c.chart.target := by
  rw [← c.center_zero]
  exact c.chart.map_source c.center_mem

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

/-- Actual equivariant inverse-function chart of the true circle action,
with smooth inverse on the full restricted target, not just at zero. -/
def nativeFixedPointEquivariantChart (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) : NativeFixedPointEquivariantChart a p := by
  let J := 𝓘(ℝ,E)
  let A := fixedPointAveragingDomain a p
  let e := chartAt E p
  let s := fixedPointHaarChartDomain a p
  let F := fixedPointTotalChartAverage a p
  let d := fderiv ℝ F
  have hps : e p ∈ s := fixedPointHaarChartDomain_mem a hp
  have hs : IsOpen s := fixedPointHaarChartDomain_isOpen a p
  have hF : ContDiffOn ℝ ∞ F s := fixedPointTotalChartAverage_contDiffOn a hp
  have hFp : ContDiffAt ℝ ∞ F (e p) := hF.contDiffAt (hs.mem_nhds hps)
  have hfd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (e p) :=
    fixedPointTotalChartAverage_hasFDerivAt a hp
  have hd : ContinuousOn d s :=
    (hF.fderiv_of_isOpen hs (m := 0) (by simp)).continuousOn
  let f := hFp.toOpenPartialHomeomorph F hfd (by simp)
  have hmem : e p ∈ f.source := hFp.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let w : Set E := s ∩ (d ⁻¹' {L : E →L[ℝ] E | IsUnit L} ∩ f.source)
  have hw : IsOpen w := by
    have H := hd.isOpen_inter_preimage hs (Units.isOpen (R := E →L[ℝ] E))
    change IsOpen (s ∩ (d ⁻¹' {L : E →L[ℝ] E | IsUnit L} ∩ f.source))
    rw [← inter_assoc]
    exact H.inter f.open_source
  have hpw : e p ∈ w := by
    refine ⟨hps,?_,hmem⟩
    change IsUnit (d (e p))
    rw [show d (e p) = (1 : E →L[ℝ] E) from hfd.fderiv]
    exact isUnit_one
  let W : TopologicalSpace.Opens M := ⟨e.source ∩ e ⁻¹' w,
    e.continuousOn.isOpen_inter_preimage e.open_source hw⟩
  have hpW : p ∈ W := ⟨mem_chart_source E p,hpw⟩
  let U := circleInvariantCore a W
  have hU : StableOpen a U := circleInvariantCore_stable a W
  let C := (e.trans f).restrOpen (U : Set M) U.isOpen
  have hC (x : M) : x ∈ C.source ↔ x ∈ e.source ∧ e x ∈ f.source ∧ x ∈ U := by
    rw [show C.source = (e.trans f).source ∩ (U : Set M) from rfl,OpenPartialHomeomorph.trans_source]
    exact and_assoc
  have hpC : p ∈ C.source :=
    (hC p).2 ⟨mem_chart_source E p,hmem,circleInvariantCore_contains_fixed a W hp hpW⟩
  have hCW {x : M} (hx : x ∈ C.source) : x ∈ e.source ∧ e x ∈ w :=
    circleInvariantCore_subset a W ((hC x).1 hx).2.2
  have hCA {x : M} (hx : x ∈ C.source) : x ∈ A := by
    have H := (hCW hx).2.1.2
    change e.symm (e x) ∈ A at H
    rwa [e.left_inv (hCW hx).1] at H
  have hstable (g : Circle) (x : M) (hx : x ∈ C.source) : a.act g x ∈ C.source := by
    have hu := hU g x ((hC x).1 hx).2.2
    have he := circleInvariantCore_subset a W hu
    -- For the IFT part, saturate the actual local diffeomorphism
    -- domain too, not just the differential-invertibility set.
    exact (hC _).2 ⟨he.1,he.2.2.2,hu⟩
  have hCeq {x : M} (hx : x ∈ C.source) :
      C x = fixedPointActualAveragedCoordinates a p ⟨x,hCA hx⟩ := by
    change F (e x) = fixedPointActualAveragedCoordinates a p ⟨x,hCA hx⟩
    exact fixedPointTotalChartAverage_on_core a p ⟨x,hCA hx⟩
  have hz : C p = 0 := (hCeq hpC).trans (fixedPointActualAveragedCoordinates_zero a hp)
  have heq (g : Circle) (x : M) (hx : x ∈ C.source) :
      C (a.act g x) = a.translateD g p (C x) := by
    rw [hCeq hx,hCeq (hstable g x hx)]
    exact fixedPointActualAveragedCoordinates_equivariant a hp g ⟨x,hCA hx⟩
  have hForward : ContMDiffOn J J ∞ C C.source := by
    change ContMDiffOn J J ∞ (F ∘ e) C.source
    exact hF.contMDiffOn.comp ((contMDiffOn_chart (I := J) (x := p)).mono
      (fun _ hx => (hCW hx).1)) (fun _ hx => (hCW hx).2.1)
  have hBackward : ContMDiffOn J J ∞ C.symm C.target := by
    intro y hy
    let x := C.symm y
    have hx : x ∈ C.source := C.map_target hy
    have hY : f (e x) = y := C.right_inv hy
    have hT : y ∈ f.target := by
      rw [← hY]
      exact f.map_source ((hC x).1 hx).2.1
    have hInv : f.symm y = e x := by
      rw [← hY,f.left_inv ((hC x).1 hx).2.1]
    have hfAt : ContDiffAt ℝ ∞ f (f.symm y) := by
      rw [hInv]
      exact hF.contDiffAt (hs.mem_nhds (hCW hx).2.1)
    have hUnit : IsUnit (d (f.symm y)) := by
      rw [hInv]
      exact (hCW hx).2.2.1
    obtain ⟨u,hu⟩ := hUnit
    have hfAt' : HasFDerivAt f (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) (f.symm y) := by
      change HasFDerivAt F (↑u : E →L[ℝ] E) (f.symm y)
      rw [hu]
      exact (hfAt.differentiableAt (by simp)).hasFDerivAt
    have hDiffInv := (f.contDiffAt_symm hT hfAt' hfAt).contMDiffAt
    have hEAt : ContMDiffAt J J ∞ e.symm (f.symm y) := by
      rw [hInv]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) p)
        (e.map_source (hCW hx).1)
    exact (hEAt.comp y hDiffInv).contMDiffWithinAt
  have hDerivative : (mfderiv J J C p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    have hm : MDifferentiableAt J J e p :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) p)
        (mem_chart_source E p)).mdifferentiableAt (by simp)
    have h0 : (mfderiv J J e p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      simpa only [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,J,e] using!
        (mfderiv_extChartAt_self (I := J) (x := p))
    have hM := mfderiv_comp p hfd.differentiableAt.mdifferentiableAt hm
    change (mfderiv J J C p : E →L[ℝ] E) = _ at hM
    rw [hM,mfderiv_eq_fderiv,hfd.fderiv,h0]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  exact ⟨C,hpC,hz,hstable,heq,hForward,hBackward,hDerivative⟩

end CannasHarness.Smooth.NativeCartanExcision
