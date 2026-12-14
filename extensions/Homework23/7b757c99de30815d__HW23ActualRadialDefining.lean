import CannasHarness.HW23ActualSmallCircleMetricLimit

/-! Genuine radial defining function for an actual ordinary chart disk.
The signed squared distance has a nonzero native differential at every
point of the true boundary circle, with the original radian parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set ChartedSpace IsManifold Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualRadialDefining
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

private def radialRe : E →L[ℝ] ℝ :=
  Complex.reCLM.comp e.toContinuousLinearEquiv.toContinuousLinearMap

private def radialIm : E →L[ℝ] ℝ :=
  Complex.imCLM.comp e.toContinuousLinearEquiv.toContinuousLinearMap

/-- Polynomial signed squared distance in the true ordinary chart. -/
def chartRadialDefining (r : ℝ) (y : E) : ℝ :=
  (e (y-z₀)).re ^ 2 + (e (y-z₀)).im ^ 2 - r ^ 2

/-- The actual ambient defining function, using the same ordinary chart
as the actual excision and not a freely chosen normal coordinate. -/
def nativeRadialDefining (r : ℝ) (q : M) : ℝ :=
  chartRadialDefining p e r (c q)

def chartRadialCovector (y : E) : E →L[ℝ] ℝ :=
  (2*(e (y-z₀)).re) • radialRe e + (2*(e (y-z₀)).im) • radialIm e

theorem chartRadialDefining_eq (r : ℝ) (y : E) :
    chartRadialDefining p e r y = dist y z₀ ^ 2 - r ^ 2 := by
  rw [chartRadialDefining,dist_eq_norm,← e.norm_map (y-z₀),Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem nativeRadialDefining_nonneg_iff (r : ℝ) (hr : 0 ≤ r) (q : M) :
    0 ≤ nativeRadialDefining p e r q ↔ r ≤ dist (c q) z₀ := by
  rw [nativeRadialDefining,chartRadialDefining_eq,sub_nonneg]
  exact sq_le_sq₀ hr dist_nonneg

theorem nativeRadialDefining_eq_zero_iff (r : ℝ) (hr : 0 ≤ r) (q : M) :
    nativeRadialDefining p e r q = 0 ↔ dist (c q) z₀ = r := by
  rw [nativeRadialDefining,chartRadialDefining_eq,sub_eq_zero]
  exact sq_eq_sq₀ dist_nonneg hr

private theorem translatedCLM_hasFDerivAt
    (L : E →L[ℝ] ℝ) (z y : E) :
    HasFDerivAt (fun x => L (x-z)) L y := by
  have hh := L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hh

theorem chartRadialDefining_hasFDerivAt (r : ℝ) (y : E) :
    HasFDerivAt (chartRadialDefining p e r) (chartRadialCovector p e y) y := by
  have hR := translatedCLM_hasFDerivAt (radialRe e) z₀ y
  have hI := translatedCLM_hasFDerivAt (radialIm e) z₀ y
  have hd := ((hR.pow 2).add (hI.pow 2)).sub_const (r^2)
  change HasFDerivAt (chartRadialDefining p e r)
    (((2:ℕ) • (radialRe e (y-z₀)) ^ (2-1:ℕ)) • radialRe e +
     ((2:ℕ) • (radialIm e (y-z₀)) ^ (2-1:ℕ)) • radialIm e) y at hd
  have hReEq : radialRe e (y-z₀) = (e (y-z₀)).re := rfl
  have hImEq : radialIm e (y-z₀) = (e (y-z₀)).im := rfl
  rw [hReEq,hImEq] at hd
  simpa only [Nat.reduceSubDiff,pow_one,two_nsmul,two_mul,chartRadialCovector] using hd

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual chain-rule evaluation in the inverse chart. This identifies
the true manifold differential, not just the model derivative. -/
theorem nativeRadialDefining_mfderiv_inverse (r : ℝ) (y : E)
    (hy : y ∈ (c).target) (u : E) :
    let q := (c).symm y
    (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q)
      (ordinaryChartInverseD p y u) = chartRadialCovector p e y u := by
  let q := (c).symm y
  let D : E →L[ℝ] E := mfderiv IE IE c q
  have hq : (c) q = y := (c).right_inv hy
  have hqs : q ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := IE)]
    exact (c).map_target hy
  have hc : MDifferentiableAt IE IE c q := mdifferentiableAt_extChartAt hqs
  have hf : MDifferentiableAt IE IR (chartRadialDefining p e r) (c q) :=
    (chartRadialDefining_hasFDerivAt p e r (c q)).differentiableAt.mdifferentiableAt
  have hh := mfderiv_comp q hf hc
  rw [mfderiv_eq_fderiv,hq,(chartRadialDefining_hasFDerivAt p e r y).fderiv] at hh
  change (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q) =
    (chartRadialCovector p e y).comp D at hh
  have hi : D.comp (ordinaryChartInverseD p y) = ContinuousLinearMap.id ℝ E := by
    have hd := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IE) hy
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hd
    exact hd
  have hD : D (ordinaryChartInverseD p y u) = u :=
    congrArg (fun L : E →L[ℝ] E => L u) hi
  change (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q)
    (ordinaryChartInverseD p y u) = _
  rw [hh,ContinuousLinearMap.comp_apply,hD]

/-- Since the radial unit direction is genuine, the actual defining
function vanishes on the original coordinate circle and its actual
manifold differential takes the positive value 2r on the radial
inverse-chart tangent. In particular that differential is nonzero. -/
theorem nativeRadialDefining_regular_circle (r t : ℝ) (hr : 0 < r)
    (hy : ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    let y := ordinaryFixedPointChartCircle p e r t
    let q := (c).symm y
    let v := ordinaryChartInverseD p y (e.symm (ordinaryUnitClock t))
    nativeRadialDefining p e r q = 0 ∧
    (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q) v = 2*r ∧
    (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q) ≠ 0 := by
  let y := ordinaryFixedPointChartCircle p e r t
  let q := (c).symm y
  let a := ordinaryUnitClock t
  let u := e.symm a
  have hq : c q = y := (c).right_inv hy
  have hDist : dist y z₀ = r := by
    change dist (z₀+r • u) z₀ = r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      show u = e.symm a from rfl,e.symm.norm_map,show ‖a‖ = 1 from ordinaryUnitClock_norm t,mul_one]
  have hZero : nativeRadialDefining p e r q = 0 := by
    apply (nativeRadialDefining_eq_zero_iff p e r hr.le q).mpr
    rwa [hq]
  have ha : a.re*a.re+a.im*a.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,show ‖a‖ = 1 from ordinaryUnitClock_norm t,one_pow]
  have heq : e (y-z₀) = r • a := by
    change e ((z₀+r • u)-z₀) = r • a
    rw [add_sub_cancel_left,map_smul,show u = e.symm a from rfl,e.apply_symm_apply]
  have hC : chartRadialCovector p e y u = 2*r := by
    have hu : e u = a := e.apply_symm_apply a
    simp only [chartRadialCovector,add_apply,smul_apply,smul_eq_mul,radialRe,radialIm,
      ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
    change (2*(e (y-z₀)).re)*(e u).re + (2*(e (y-z₀)).im)*(e u).im = 2*r
    rw [heq,hu]
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith only [congrArg (fun x : ℝ => (2*r)*x) ha]
  have hE := (nativeRadialDefining_mfderiv_inverse p e r y hy u).trans hC
  refine ⟨hZero,hE,?_⟩
  intro h
  change (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q) = 0 at h
  change (show E →L[ℝ] ℝ from mfderiv IE IR (nativeRadialDefining p e r) q)
      (ordinaryChartInverseD p y u) = 2*r at hE
  rw [h,zero_apply] at hE
  linarith

#print axioms nativeRadialDefining_nonneg_iff
#print axioms chartRadialDefining_hasFDerivAt
#print axioms nativeRadialDefining_mfderiv_inverse
#print axioms nativeRadialDefining_regular_circle
end CannasHarness.Smooth.HW23ActualRadialDefining
