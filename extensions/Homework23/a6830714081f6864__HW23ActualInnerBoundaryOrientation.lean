import CannasHarness.HW23ActualSmallCircleMetricLimit

/-! Actual native outward-first inner-boundary sign in an ordinary chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped BigOperators Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The genuine clockwise inverse-chart parametrization of the inner
circle, using the original ordinary chart and full radian time. -/
def actualClockwiseNativeCircle (r t : ℝ) : M :=
  (c).symm (ordinaryFixedPointChartCircle p e r (-t))

omit [IsManifold IE ∞ M] in
theorem actualClockwiseNativeCircle_endpoints (r : ℝ) :
    actualClockwiseNativeCircle p e r (2*Real.pi) = actualClockwiseNativeCircle p e r 0 := by
  have hx : Complex.I * ((-(2*Real.pi) : ℝ) : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  simp only [actualClockwiseNativeCircle,ordinaryFixedPointChartCircle,ordinaryUnitClock,neg_zero,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,hx,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

private theorem nativeVelocity_of_chart
    (u : ℝ → E) (t : ℝ) (v : E) (hd : HasDerivAt u v t)
    (hy : u t ∈ (c).target) :
    (show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ u) t) 1 =
      ordinaryChartInverseD p (u t) v := by
  have hsm : ContMDiffAt IE IE ∞ (c).symm (u t) := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hc : (show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ u) t) =
       (ordinaryChartInverseD p (u t)).comp
         (show ℝ →L[ℝ] E from mfderiv IR IE u t) :=
    mfderiv_comp t (hsm.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
  rw [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv,hd.deriv] at hh
  exact hh

omit [IsManifold IE ∞ M] in
private theorem clockwiseChart_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s : ℝ => ordinaryFixedPointChartCircle p e r (-s))
      (-(r • e.symm (Complex.I * ordinaryUnitClock (-t)))) t := by
  have ht : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have hh := (ordinaryFixedPointChartCircle_hasDerivAt p e r (-t)).scomp t ht
  have hForm : (ordinaryFixedPointChartCircle p e r ∘ Neg.neg) =
      (fun s : ℝ => ordinaryFixedPointChartCircle p e r (-s)) := rfl
  rw [hForm] at hh
  simpa only [neg_smul,one_smul] using hh

/-- The velocity of the actual clockwise map is the negative of the
forward velocity at the same point, not just a formal sign assignment. -/
theorem actualClockwiseNativeCircle_velocity (r t : ℝ)
    (hy : ordinaryFixedPointChartCircle p e r (-t) ∈ (c).target) :
    (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1 =
      -((show ℝ →L[ℝ] E from mfderiv IR IE
        (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) (-t)) 1) := by
  have hw := nativeVelocity_of_chart p _ t _ (clockwiseChart_hasDerivAt p e r t) hy
  change (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1 =
    ordinaryChartInverseD p (ordinaryFixedPointChartCircle p e r (-t))
      (-(r • e.symm (Complex.I * ordinaryUnitClock (-t)))) at hw
  rw [hw,map_neg,ordinaryNativeFixedPointCircle_velocity p e r (-t) hy]

/-- The determinant of the two actual native vectors after reading them
back in the original ordinary chart and prescribed oriented plane frame. -/
def actualInnerBoundaryFrameDet (r t : ℝ) : ℝ :=
  let y := ordinaryFixedPointChartCircle p e r (-t)
  let q := (c).symm y
  let vOut := (show ℝ →L[ℝ] E from mfderiv IR IE
    (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e (r-s) (-t))) 0) 1
  let vBdy := (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1
  let D : E →L[ℝ] E := mfderiv IE IE c q
  (e (D vOut)).re * (e (D vBdy)).im - (e (D vOut)).im * (e (D vBdy)).re

/-- The actual outward-first pair at the excised inner chart circle:
take inward radial motion on the disk and the clockwise boundary
velocity. Reading both actual native vectors back in the actual chart
gives determinant r in the chosen oriented frame. The same radial path
really enters the removed disk when its parameter increases from zero. -/
theorem actualInnerBoundary_chartOrientedPair (r t : ℝ)
    (hy : ordinaryFixedPointChartCircle p e r (-t) ∈ (c).target) :
    actualInnerBoundaryFrameDet p e r t = r ∧
    ∀ s : ℝ, 0 < s → s < r → dist (ordinaryFixedPointChartCircle p e (r-s) (-t)) z₀ < r := by
  let a := ordinaryUnitClock (-t)
  let y := ordinaryFixedPointChartCircle p e r (-t)
  let D : E →L[ℝ] E := mfderiv IE IE c ((c).symm y)
  have hInv : D.comp (ordinaryChartInverseD p y) = ContinuousLinearMap.id ℝ E := by
    have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IE) hy
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hi
    exact hi
  let ρ : ℝ → E := fun s => ordinaryFixedPointChartCircle p e (r-s) (-t)
  have hArg : HasDerivAt (fun s : ℝ => r-s) (-1) 0 := (hasDerivAt_id (0:ℝ)).const_sub r
  have hρ : HasDerivAt ρ (-(e.symm a)) 0 := by
    have hh := (hArg.smul_const (e.symm a)).const_add z₀
    simpa only [ρ,a,ordinaryFixedPointChartCircle,neg_smul,one_smul] using hh
  have hY : ρ 0 = y := by simp only [ρ,y,sub_zero]
  have hOut :=
    nativeVelocity_of_chart p ρ 0 _ hρ (hY.symm ▸ hy)
  have hBdy :=
    nativeVelocity_of_chart p _ t _ (clockwiseChart_hasDerivAt p e r t) hy
  change (e (D ((show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ ρ) 0) 1))).re *
      (e (D ((show ℝ →L[ℝ] E from mfderiv IR IE
        ((c).symm ∘ (fun s : ℝ => ordinaryFixedPointChartCircle p e r (-s))) t) 1))).im -
      (e (D ((show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ ρ) 0) 1))).im *
      (e (D ((show ℝ →L[ℝ] E from mfderiv IR IE
        ((c).symm ∘ (fun s : ℝ => ordinaryFixedPointChartCircle p e r (-s))) t) 1))).re = r ∧ _
  rw [hOut,hY,hBdy]
  have hl (v : E) : D (ordinaryChartInverseD p y v) = v :=
    congrArg (fun L : E →L[ℝ] E => L v) hInv
  rw [hl,hl]
  constructor
  · change (e (-(e.symm a))).re * (e (-(r • e.symm (Complex.I * a)))).im -
      (e (-(e.symm a))).im * (e (-(r • e.symm (Complex.I * a)))).re = r
    have ha : a.re*a.re+a.im*a.im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,ordinaryUnitClock_norm,one_pow]
    simp only [map_neg,map_smul,e.apply_symm_apply,Complex.neg_re,Complex.neg_im,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    nlinarith only [congrArg (fun x : ℝ => r*x) ha]
  · intro s hs hsr
    change dist (z₀ + (r-s) • e.symm a) z₀ < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hsr),
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
    linarith

#print axioms actualClockwiseNativeCircle_endpoints
#print axioms actualClockwiseNativeCircle_velocity
#print axioms actualInnerBoundary_chartOrientedPair
end CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
