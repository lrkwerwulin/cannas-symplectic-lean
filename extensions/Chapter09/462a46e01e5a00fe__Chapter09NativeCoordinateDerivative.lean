import CannasHarness.Chapter09FiniteNativeChartBalls
import CannasHarness.Chapter09ConvexNearIdentityEstimate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeCoordinateDerivative
open Ch09FiniteNativeChartBalls Ch09ConvexNearIdentityEstimate
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

theorem coordinateMap_smoothOn (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source) :
    ContDiffOn ℝ ∞ (coordinateMap d f) (coordinateDomain d) := by
  have hInverse : ContMDiffOn IE IE ∞ (chartAt E d.center).symm (coordinateDomain d) :=
    (contMDiffOn_chart_symm (I := IE) (n := ∞) (x := d.center)).mono (coordinateDomain_subset d)
  have hComp : ContMDiffOn IE IE ∞ (f ∘ (chartAt E d.center).symm) (coordinateDomain d) :=
    hf.comp_contMDiffOn hInverse
  exact contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_chart (I := IE) (n := ∞) (x := d.center)).comp hComp hImage)

theorem coordinateMap_derivative (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (x : E) (hx : x ∈ coordinateDomain d) :
    HasFDerivAt (coordinateMap d f) (fderiv ℝ (coordinateMap d f) x) x :=
  ((coordinateMap_smoothOn d f hf hImage).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp) |>.hasFDerivAt

/-- The ACTUAL coordinate derivative is the conjugated true native derivative,
with both REAL chart derivatives; this is not a supplied coordinate identity. -/
theorem coordinateMap_native_derivative (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (x : E) (hx : x ∈ coordinateDomain d) :
    fderiv ℝ (coordinateMap d f) x =
      (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) (f ((chartAt E d.center).symm x))).comp
        ((show E →L[ℝ] E from mfderiv IE IE f ((chartAt E d.center).symm x)).comp
          (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center).symm x)) := by
  have hci := ((contMDiffOn_chart_symm (I := IE) (n := ∞) (x := d.center)).contMDiffAt
    ((chartAt E d.center).open_target.mem_nhds (coordinateDomain_subset d hx))).mdifferentiableAt (by simp)
  have hfi := hf.mdifferentiableAt (x := (chartAt E d.center).symm x) (by simp)
  have hcf := ((contMDiffOn_chart (I := IE) (n := ∞) (x := d.center)).contMDiffAt
    ((chartAt E d.center).open_source.mem_nhds (hImage x hx))).mdifferentiableAt (by simp)
  have hInner : (mfderiv IE IE (f ∘ (chartAt E d.center).symm) x : E →L[ℝ] E) =
      (show E →L[ℝ] E from mfderiv IE IE f ((chartAt E d.center).symm x)).comp
        (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center).symm x) := mfderiv_comp x hfi hci
  have hTotal : (mfderiv IE IE (coordinateMap d f) x : E →L[ℝ] E) =
      (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) (f ((chartAt E d.center).symm x))).comp
        (show E →L[ℝ] E from mfderiv IE IE (f ∘ (chartAt E d.center).symm) x) :=
    mfderiv_comp x hcf (hfi.comp x hci)
  rw [hInner,mfderiv_eq_fderiv] at hTotal
  exact hTotal

/-- A true bound on the ACTUAL coordinate derivative yields native immersion
at each point of the inner chart, not merely an invertible coordinate witness. -/
theorem native_derivative_injective (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (hBound : ∀ x ∈ coordinateDomain d,
      ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ))
    (p : N) (hp : p ∈ small d) : Function.Injective (mfderiv IE IE f p) := by
  let c := chartAt E d.center
  let x := c p
  have hx := small_coordinate_mem d p hp
  have hcp : c.symm x = p := c.left_inv hp.1
  have hDg := linear_injective (fderiv ℝ (coordinateMap d f) x) (1/2 : ℝ) (by norm_num) (hBound x hx)
  let a := Ch09NativeInverseCriterion.chartPartial (E := E) d.center
  have hxT : x ∈ a.symm.source := c.map_source hp.1
  have hSurj : Function.Surjective (show E →L[ℝ] E from mfderiv IE IE c.symm x) :=
    ((a.symm.isLocalDiffeomorphAt IE IE ∞ hxT).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hChain := coordinateMap_native_derivative d f hf hImage x hx
  have hChain' : fderiv ℝ (coordinateMap d f) x =
      (show E →L[ℝ] E from mfderiv IE IE c (f p)).comp
        ((show E →L[ℝ] E from mfderiv IE IE f p).comp
          (show E →L[ℝ] E from mfderiv IE IE c.symm x)) := by
    change fderiv ℝ (coordinateMap d f) x =
      (show E →L[ℝ] E from mfderiv IE IE c (f (c.symm x))).comp
        ((show E →L[ℝ] E from mfderiv IE IE f (c.symm x)).comp
          (show E →L[ℝ] E from mfderiv IE IE c.symm x)) at hChain
    rw [hcp] at hChain
    exact hChain
  change Function.Injective (show E →L[ℝ] E from mfderiv IE IE f p)
  intro u v huv
  obtain ⟨u',hu'⟩ := hSurj u
  obtain ⟨v',hv'⟩ := hSurj v
  have hgv : fderiv ℝ (coordinateMap d f) x u' = fderiv ℝ (coordinateMap d f) x v' := by
    rw [hChain']
    change (show E →L[ℝ] E from mfderiv IE IE c (f p))
        ((show E →L[ℝ] E from mfderiv IE IE f p) ((show E →L[ℝ] E from mfderiv IE IE c.symm x) u')) =
      (show E →L[ℝ] E from mfderiv IE IE c (f p))
        ((show E →L[ℝ] E from mfderiv IE IE f p) ((show E →L[ℝ] E from mfderiv IE IE c.symm x) v'))
    rw [hu',hv',huv]
  rw [← hu',← hv',hDg hgv]

/-- The literal coordinate segment argument proves actual map injectivity
on the smaller REAL native chart-ball. -/
theorem small_injOn (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (hBound : ∀ x ∈ coordinateDomain d,
      ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ)) :
    InjOn f (small d) := by
  have hInj := convex_injOn (coordinateMap d f) (fderiv ℝ (coordinateMap d f))
    (coordinateDomain d) (convex_ball _ _) (1/2 : ℝ) (by norm_num)
    (fun x hx => (coordinateMap_derivative d f hf hImage x hx).hasFDerivWithinAt) hBound
  intro p hp q hq hpq
  have heq : coordinateMap d f ((chartAt E d.center) p) = coordinateMap d f ((chartAt E d.center) q) := by
    change (chartAt E d.center) (f ((chartAt E d.center).symm ((chartAt E d.center) p))) =
      (chartAt E d.center) (f ((chartAt E d.center).symm ((chartAt E d.center) q)))
    rw [(chartAt E d.center).left_inv hp.1,(chartAt E d.center).left_inv hq.1,hpq]
  exact (chartAt E d.center).injOn hp.1 hq.1
    (hInj (small_coordinate_mem d p hp) (small_coordinate_mem d q hq) heq)

#print axioms coordinateMap_smoothOn
#print axioms coordinateMap_derivative
#print axioms coordinateMap_native_derivative
#print axioms native_derivative_injective
#print axioms small_injOn
end CannasHarness.Smooth.Ch09NativeCoordinateDerivative
