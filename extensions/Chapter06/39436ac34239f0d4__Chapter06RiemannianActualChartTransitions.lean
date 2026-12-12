import CannasHarness.Chapter06RiemannianKoszulCoordinateIdentity
import CannasHarness.Chapter06RiemannianActualChartMetric

/-! The chart transformation applies to the manifold's original
metric and its original smooth charts, without a supplier premise. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] [T2Space M] in
def actualOverlap (p q : M) : Set E :=
  (extChartAt IE p).target ∩ ((extChartAt IE p).symm ⁻¹' (extChartAt IE q).source)

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] [T2Space M] in
def actualChange (p q : M) : E → E := extChartAt IE q ∘ (extChartAt IE p).symm

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold IE ∞ M] in
theorem actualOverlap_open (p q : M) : IsOpen (actualOverlap (E := E) p q) :=
  (continuousOn_extChartAt_symm (I := IE) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := IE) p) (isOpen_extChartAt_source (I := IE) q)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem actualChange_smooth (p q : M) : ContDiffOn ℝ ∞ (actualChange (E := E) p q) (actualOverlap (E := E) p q) := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  have hL : ContMDiffOn IE IE ∞ c.symm (actualOverlap (E := E) p q) :=
    (contMDiffOn_extChartAt_symm p).mono inter_subset_left
  have hD : ContMDiffOn IE IE ∞ d d.source := by
    simpa only [d,extChartAt_source] using (contMDiffOn_extChartAt (I := IE) (x := q) (n := ∞))
  exact (hD.comp hL inter_subset_right).contDiffOn

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold IE ∞ M] in
theorem actualChange_mapsTo_target (p q : M) :
    MapsTo (actualChange (E := E) p q) (actualOverlap (E := E) p q) (extChartAt IE q).target :=
  fun _ hy => (extChartAt IE q).map_source hy.2

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem actualChange_derivative (p q : M) {y : E} (hy : y ∈ actualOverlap (E := E) p q) :
    let c := extChartAt IE p
    let d := extChartAt IE q
    fderiv ℝ (actualChange (E := E) p q) y =
      (show E →L[ℝ] E from mfderiv IE IE d (c.symm y)).comp
        (show E →L[ℝ] E from mfderiv IE IE c.symm y) := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  have hc : MDifferentiableAt IE IE c.symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hrel : c.symm y ∈ d.source := hy.2
  have hp : c.symm y ∈ (chartAt E q).source := by simpa only [d,extChartAt_source] using hrel
  have hd : MDifferentiableAt IE IE d (c.symm y) := mdifferentiableAt_extChartAt hp
  have h := mfderiv_comp y hd hc
  rw [mfderiv_eq_fderiv] at h
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem actualChange_surjective (p q : M) {y : E} (hy : y ∈ actualOverlap (E := E) p q) :
    Function.Surjective (fderiv ℝ (actualChange (E := E) p q) y) := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  have hC := isInvertible_mfderivWithin_extChartAt_symm (I := IE) hy.1
  rw [show range IE = (univ : Set E) from by simp,mfderivWithin_univ] at hC
  have hD := isInvertible_mfderiv_extChartAt (I := IE) hy.2
  obtain ⟨C,hC⟩ := hC
  obtain ⟨D,hD⟩ := hD
  rw [actualChange_derivative p q hy]
  change Function.Surjective ((show E →L[ℝ] E from mfderiv IE IE d (c.symm y)).comp
    (show E →L[ℝ] E from mfderiv IE IE c.symm y))
  rw [← hC,← hD]
  exact D.surjective.comp C.surjective

omit [T2Space M] in
/-- The true chart Gram operators describe the same tangent metric on
their overlap, with exactly the actual coordinate Jacobian. -/
theorem original_chartGram_change (G : SmoothRiemannianMetric E M) (p q : M) {y : E}
    (hy : y ∈ actualOverlap (E := E) p q) (u v : E) :
    chartGram G p y u v = chartGram G q (actualChange (E := E) p q y)
      (fderiv ℝ (actualChange (E := E) p q) y u) (fderiv ℝ (actualChange (E := E) p q) y v) := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  let m := c.symm y
  let D := fderiv ℝ (actualChange (E := E) p q) y
  let R := trivializationAt E (TangentSpace IE) q
  have hms : m ∈ d.source := hy.2
  have hmc : m ∈ (chartAt E q).source := by simpa only [d,extChartAt_source] using hms
  have hm : m ∈ R.baseSet := by simpa only [R,TangentBundle.trivializationAt_baseSet] using hmc
  have hP : d.symm (actualChange (E := E) p q y) = m := d.left_inv hy.2
  have hEq (w : E) : chartFrame p w m = chartFrame q (D w) m := by
    have hwd := congrArg (fun L : E →L[ℝ] E => L w) (actualChange_derivative p q hy)
    change D w = (show E →L[ℝ] E from mfderiv IE IE d m)
      ((show E →L[ℝ] E from mfderiv IE IE c.symm y) w) at hwd
    have hl : (show E →L[ℝ] E from mfderiv IE IE d m) =
        (show E →L[ℝ] E from R.continuousLinearMapAt ℝ m) :=
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hmc).symm
    have hv : (show E from mfderiv IE IE c.symm y w) = (show E from chartFrame p w m) :=
      (chartFrame_eq_actual_dinverse p hy.1 w).symm
    have ht := hwd.trans (congrArg₂ (fun (B : E →L[ℝ] E) (w : E) => B w) hl hv)
    change D w = R.continuousLinearMapAt ℝ m (chartFrame p w m) at ht
    change chartFrame p w m = R.symmL ℝ m (D w)
    rw [ht,R.symmL_continuousLinearMapAt hm]
  have hG : (G.metric m).bilinear (chartFrame p u m) (chartFrame p v m) =
      (G.metric (d.symm (actualChange (E := E) p q y))).bilinear
        (chartFrame q (D u) (d.symm (actualChange (E := E) p q y))) (chartFrame q (D v) (d.symm (actualChange (E := E) p q y))) := by
    rw [hP,hEq u,hEq v]
  exact (chartGram_apply G p y u v).trans (hG.trans (chartGram_apply G q _ _ _).symm)

/-- Under the original atlas transition, the actual metric connection
has the exact inhomogeneous Hessian correction. -/
theorem original_christoffel_chart_change (G : SmoothRiemannianMetric E M) (p q : M) {y : E}
    (hy : y ∈ actualOverlap (E := E) p q) (u v : E) :
    let φ := actualChange (E := E) p q
    let D := fderiv ℝ φ y
    D (christoffel (chartGram G p) y u v) =
      christoffel (chartGram G q) (φ y) (D u) (D v) + fderiv ℝ (fderiv ℝ φ) y u v := by
  let h := actual_chart_metric G p
  have hs : IsSmoothChartMetric (actualOverlap (E := E) p q) (chartGram G p) :=
    ⟨actualOverlap_open p q, h.smooth.mono inter_subset_left,
      fun y hy => h.symmetric y hy.1, fun y hy => h.positive y hy.1⟩
  exact christoffel_coordinate_change hs (actual_chart_metric G q) (actualChange_smooth p q)
    (actualChange_mapsTo_target p q) (fun _ hz => original_chartGram_change G p q hz)
    hy (actualChange_surjective p q hy) u v

#print axioms actualChange_derivative
#print axioms actualChange_surjective
#print axioms original_chartGram_change
#print axioms original_christoffel_chart_change

end CannasHarness.Smooth.Ch06RiemannianCoordinates
