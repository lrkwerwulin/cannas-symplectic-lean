import CannasHarness.HW23NativeExteriorOneSmooth

/-! Real pullback of a genuine smooth covector field by a native map,
with its exact chart expression as a germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualMapInCharts (f : M → M) (x y : M) : E → E :=
  extChartAt IM y ∘ f ∘ (extChartAt IM x).symm

def pullNativeCovector (f : M → M)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) (q : M) : TangentSpace IM q →L[ℝ] ℝ :=
  (w (f q)).comp (mfderiv IM IM f q)

theorem pullNativeCovector_smooth
    (f : M → M) (hf : ContMDiff IM IM ∞ f)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2)) :
    ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => pullNativeCovector M f w u.1 u.2) :=
  hw.comp (hf.contMDiff_tangentMap (by simp))

theorem actualMapInCharts_contDiffAt (f : M → M) (hf : ContMDiff IM IM 2 f)
    (x y : M) {q : E} (hqx : q ∈ (extChartAt IM x).target)
    (hqy : f ((extChartAt IM x).symm q) ∈ (extChartAt IM y).source) :
    ContDiffAt ℝ 2 (actualMapInCharts M f x y) q := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  have hA : ContMDiffAt IM IM 2 a.symm q :=
    (contMDiffOn_extChartAt_symm (I := IM) (n := 2) x).contMDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hqx)
  have hqy' : f (a.symm q) ∈ (chartAt E y).source := by
    simpa [a,extChartAt_source] using hqy
  have hB : ContMDiffAt IM IM 2 b (f (a.symm q)) :=
    contMDiffAt_extChartAt' (I := IM) hqy'
  exact (hB.comp q ((hf (a.symm q)).comp q hA)).contDiffAt

theorem chartCovector_pullNative_germ (f : M → M) (hf : ContMDiff IM IM 2 f)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : f p ∈ (extChartAt IM y).source) :
    chartCovector M x (pullNativeCovector M f w) =ᶠ[𝓝 (extChartAt IM x p)]
      pullCovector (actualMapInCharts M f x y) (chartCovector M y w) := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualMapInCharts M f x y
  have hx_nhds : a.target ∈ 𝓝 (a p) :=
    (standardExtChartTarget_open M x).mem_nhds (a.map_source hx)
  have hcont : ContinuousAt (f ∘ a.symm) (a p) :=
    hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm' (I := IM) hx)
  have hy_nhds : b.source ∈ 𝓝 ((f ∘ a.symm) (a p)) := by
    change b.source ∈ 𝓝 (f (a.symm (a p)))
    rw [a.left_inv hx]
    exact extChartAt_source_mem_nhds' hy
  filter_upwards [hx_nhds,hcont.preimage_mem_nhds hy_nhds] with q hqx hqy
  have hi : b.symm (g q) = f (a.symm q) := b.left_inv hqy
  have hdG : MDifferentiableAt IM IM g q :=
    (mdifferentiableAt_iff_differentiableAt).2
      ((actualMapInCharts_contDiffAt M f hf x y hqx hqy).differentiableAt (by simp))
  have hdA : MDifferentiableAt IM IM a.symm q := by
    simpa [a,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := IM) hqx
  have hdB : MDifferentiableAt IM IM b.symm (g q) := by
    have htarget : g q ∈ b.target := b.map_source hqy
    simpa [b,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := IM) htarget
  have hdF : MDifferentiableAt IM IM f (a.symm q) := (hf (a.symm q)).mdifferentiableAt (by simp)
  have hEq : (b.symm ∘ g) =ᶠ[𝓝 q] (f ∘ a.symm) := by
    have hqcont : ContinuousAt (f ∘ a.symm) q :=
      hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' (I := IM) hqx)
    filter_upwards [hqcont.preimage_mem_nhds (extChartAt_source_mem_nhds' hqy)] with s hs
    exact b.left_inv hs
  have hD := hEq.mfderiv_eq (I := IM) (I' := IM)
  rw [mfderiv_comp q hdB hdG,mfderiv_comp q hdF hdA,mfderiv_eq_fderiv] at hD
  unfold chartCovector pullNativeCovector pullCovector
  change ((w (f (a.symm q))).comp (mfderiv IM IM f (a.symm q))).comp (mfderiv IM IM a.symm q) =
    ((w (b.symm (g q))).comp (mfderiv IM IM b.symm (g q))).comp (fderiv ℝ g q)
  ext v
  have hDv : mfderiv IM IM b.symm (g q) (fderiv ℝ g q v) =
      mfderiv IM IM f (a.symm q) (mfderiv IM IM a.symm q v) :=
    congrArg (fun L : E →L[ℝ] E => L v) hD
  change w (f (a.symm q)) (mfderiv IM IM f (a.symm q) (mfderiv IM IM a.symm q v)) =
    w (b.symm (g q)) (mfderiv IM IM b.symm (g q) (fderiv ℝ g q v))
  rw [hDv,hi]

theorem actualMapInCharts_chain (f : M → M) (hf : ContMDiff IM IM 2 f)
    (x y p : M) (hx : p ∈ (extChartAt IM x).source)
    (hy : f p ∈ (extChartAt IM y).source) :
    (fderiv ℝ (actualMapInCharts M f x y) (extChartAt IM x p)).comp
      (mfderiv IM IM (extChartAt IM x) p) =
    (mfderiv IM IM (extChartAt IM y) (f p)).comp (mfderiv IM IM f p) := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualMapInCharts M f x y
  have hi : a.symm (a p) = p := a.left_inv hx
  have hdiff : ContDiffAt ℝ 2 g (a p) :=
    actualMapInCharts_contDiffAt M f hf x y (a.map_source hx) (by
      change f (a.symm (a p)) ∈ b.source
      rw [hi]
      exact hy)
  have hA : MDifferentiableAt IM IM a p := mdifferentiableAt_extChartAt (I := IM) (by
    simpa [extChartAt_source] using hx)
  have hG : MDifferentiableAt IM IM g (a p) :=
    (mdifferentiableAt_iff_differentiableAt).2 (hdiff.differentiableAt (by simp))
  have hB : MDifferentiableAt IM IM b (f p) := mdifferentiableAt_extChartAt (I := IM) (by
    simpa [extChartAt_source] using hy)
  have hF : MDifferentiableAt IM IM f p := (hf p).mdifferentiableAt (by simp)
  have h : (g ∘ a) =ᶠ[𝓝 p] (b ∘ f) := by
    filter_upwards [extChartAt_source_mem_nhds' (I := IM) hx] with q hq
    change b (f (a.symm (a q))) = b (f q)
    rw [a.left_inv hq]
  have hd := h.mfderiv_eq (I := IM) (I' := IM)
  rw [mfderiv_comp p hG hA,mfderiv_comp p hB hF,mfderiv_eq_fderiv] at hd
  exact hd

#print axioms pullNativeCovector_smooth
#print axioms actualMapInCharts_contDiffAt
#print axioms chartCovector_pullNative_germ
#print axioms actualMapInCharts_chain

end CannasHarness.HW23
