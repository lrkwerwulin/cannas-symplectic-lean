import CannasHarness.HW23LocalOneNaturality
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The same degree-one derivative on a true interior chart overlap
of a real manifold without boundary. The transition is Mathlib's
actual extChartAt transition, not a supplied comparison map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 2 M]

local notation "IM" => 𝓘(ℝ,E)

def actualCoordChange (x y : M) : E → E :=
  extChartAt IM y ∘ (extChartAt IM x).symm

omit [IsManifold IM 2 M] in
theorem actualCoordChange_at (x y p : M) (hx : p ∈ (extChartAt IM x).source) :
    actualCoordChange M x y (extChartAt IM x p) = extChartAt IM y p := by
  change extChartAt IM y ((extChartAt IM x).symm (extChartAt IM x p)) = _
  rw [(extChartAt IM x).left_inv hx]

theorem actualCoordChange_contDiff (x y : M) {q : E}
    (hq : q ∈ ((extChartAt IM x).symm.trans (extChartAt IM y)).source) :
    ContDiffAt ℝ 2 (actualCoordChange M x y) q := by
  have h := contDiffWithinAt_ext_coord_change (I := IM) (n := 2) y x hq
  simpa [actualCoordChange, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h

omit [IsManifold IM 2 M] in
theorem actualCoordChange_source (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source) :
    extChartAt IM x p ∈ ((extChartAt IM x).symm.trans (extChartAt IM y)).source := by
  refine ⟨(extChartAt IM x).map_source hx, ?_⟩
  change (extChartAt IM x).symm (extChartAt IM x p) ∈ (extChartAt IM y).source
  rwa [(extChartAt IM x).left_inv hx]

def chartCovector (x : M) (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ) (q : E) : E →L[ℝ] ℝ :=
  (w ((extChartAt IM x).symm q)).comp (mfderiv IM IM (extChartAt IM x).symm q)

theorem chartCovector_germ (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source)
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ) :
    chartCovector M x w =ᶠ[𝓝 (extChartAt IM x p)]
      pullCovector (actualCoordChange M x y) (chartCovector M y w) := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualCoordChange M x y
  have hx_nhds : a.target ∈ 𝓝 (a p) := by
    simpa [a,modelWithCornersSelf_coe,range_id] using (extChartAt_target_mem_nhdsWithin' (I := IM) hx)
  have hcont : ContinuousAt a.symm (a p) :=
    continuousAt_extChartAt_symm' (I := IM) hx
  have hy_nhds : b.source ∈ 𝓝 (a.symm (a p)) := by
    rw [a.left_inv hx]
    exact extChartAt_source_mem_nhds' hy
  filter_upwards [hx_nhds, hcont.preimage_mem_nhds hy_nhds] with q hqx hqy
  have hq_inv : b.symm (g q) = a.symm q := b.left_inv hqy
  have hq_source : q ∈ (a.symm.trans b).source := ⟨hqx,hqy⟩
  have hg : ContDiffAt ℝ 2 g q := actualCoordChange_contDiff M x y hq_source
  have hdg : MDifferentiableAt IM IM g q :=
    (mdifferentiableAt_iff_differentiableAt).2 (hg.differentiableAt (by simp))
  have hdb : MDifferentiableAt IM IM b.symm (g q) := by
    have hh : g q ∈ b.target := b.map_source hqy
    simpa [b,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm (I := IM) hh
  have hgerm : (b.symm ∘ g) =ᶠ[𝓝 q] a.symm := by
    have hca : ContinuousAt a.symm q := continuousAt_extChartAt_symm'' (I := IM) hqx
    filter_upwards [hca.preimage_mem_nhds (extChartAt_source_mem_nhds' hqy)] with u hu
    exact b.left_inv hu
  have hv (v : E) : mfderiv IM IM a.symm q v =
      mfderiv IM IM b.symm (g q) (fderiv ℝ g q v) := by
    rw [← hgerm.mfderiv_eq (I := IM) (I' := IM),mfderiv_comp q hdb hdg,mfderiv_eq_fderiv]
    rfl
  unfold chartCovector pullCovector
  change (w (a.symm q)).comp (mfderiv IM IM a.symm q) =
    ((w (b.symm (g q))).comp (mfderiv IM IM b.symm (g q))).comp (fderiv ℝ g q)
  ext v
  change w (a.symm q) (mfderiv IM IM a.symm q v) =
    w (b.symm (g q)) (mfderiv IM IM b.symm (g q) (fderiv ℝ g q v))
  rw [hv,hq_inv]

theorem localOneD_congr_germ {J : Type*} [Fintype J]
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    {u v : E → E →L[ℝ] ℝ} {q : E} (h : u =ᶠ[𝓝 q] v) :
    localOneD e ε u q = localOneD e ε v q := by
  unfold localOneD
  rw [h.fderiv_eq]

theorem actual_chart_localOneD_transition {J K : Type*} [Fintype J] [Fintype K]
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (f : K → E) (φ : K → E →L[ℝ] ℝ)
    (hf : ∀ v : E, ∑ i, φ i v • f i = v)
    (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : DifferentiableAt ℝ (chartCovector M y w) (extChartAt IM y p)) :
    localOneD e ε (chartCovector M x w) (extChartAt IM x p) =
      ExteriorAlgebra.map
        (fderiv ℝ (actualCoordChange M x y) (extChartAt IM x p)).toLinearMap.dualMap
        (localOneD f φ (chartCovector M y w) (extChartAt IM y p)) := by
  let q := extChartAt IM x p
  have htransition := actualCoordChange_at M x y p hx
  have hD := actualCoordChange_contDiff M x y (actualCoordChange_source M x y p hx hy)
  have hs : DifferentiableAt ℝ (chartCovector M y w) (actualCoordChange M x y q) := by
    change DifferentiableAt ℝ (chartCovector M y w) (actualCoordChange M x y (extChartAt IM x p))
    rwa [htransition]
  rw [localOneD_congr_germ e ε (chartCovector_germ M x y p hx hy w)]
  rw [localOneD_natural e ε he f φ hf _ _ _ hD hs, htransition]

#print axioms actualCoordChange_at
#print axioms actualCoordChange_contDiff
#print axioms actualCoordChange_source
#print axioms chartCovector_germ
#print axioms localOneD_congr_germ
#print axioms actual_chart_localOneD_transition

end CannasHarness.HW23
