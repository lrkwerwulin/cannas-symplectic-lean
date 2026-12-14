import CannasHarness.Chapter25ActualTorusGlobalAngularForm

/-! On the original trivial circle bundle of §25.5, evaluate the true
native smooth angular field on actual closed quotient paths. The winding
pullback is tested both on constant-fiber lifts and true horizontal lifts.
The exact tagged-sum formulation uses no absent general integral package. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology BigOperators
namespace CannasHarness.Chapter25ActualTorusAngularPeriods
open Chapter25ActualTorusWindingGauge Chapter25ActualTorusWindingNative
open Chapter25ActualTorusGlobalAngularForm
open Smooth.Chapter23NativeAddCircleAtlas

local notation "HC" => (ModelProd ℝ (ModelProd ℝ ℝ))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))

/-- A real-parameter curve on the actual quotient product, not a covering
curve substituted for the original manifold path. -/
def nativeStraightRun (p : ℝ) (a v : CoverTotal) (s : ℝ) : Total p :=
  totalClass p (a+s • v)

private def totalHom (p : ℝ) : CoverTotal →+ Total p where
  toFun := totalClass p
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem continuous_nativeStraightRun (p : ℝ) (a v : CoverTotal) :
    Continuous (nativeStraightRun p a v) := by
  have h : Continuous (fun s : ℝ ↦ a+s • v) := continuous_const.add (continuous_id.smul continuous_const)
  exact (((AddCircle.continuous_mk' p).comp continuous_fst).prodMk
    ((baseClass_continuous p).comp continuous_snd)).comp h

/-- The preferred target chart expression is locally the same affine lift
plus a single deck vector, including at a wrapping time. -/
theorem nativeStraightRun_chart_eventually_affine
    (p : ℝ) (hp : 0 < p) (a v : CoverTotal) (s : ℝ) :
    letI := actualAddCircleChartedSpace p hp
    ∃ d : CoverTotal, totalClass p d = 0 ∧
      writtenInExtChartAt IR IT s (nativeStraightRun p a v) =ᶠ[𝓝 s]
        (fun t ↦ a+t • v+d) := by
  letI := actualAddCircleChartedSpace p hp
  let e := chartAt HC (nativeStraightRun p a v s)
  let x : CoverTotal := e (nativeStraightRun p a v s)
  let d := x-(a+s • v)
  have hx : totalClass p x = nativeStraightRun p a v s := by
    rw [← nativeChartInverse_is_totalClass p hp (nativeStraightRun p a v s) x]
    exact e.left_inv (mem_chart_source HC _)
  have hd : totalClass p d = 0 := by
    change totalHom p (x-(a+s • v)) = 0
    rw [map_sub]
    change totalClass p x-totalClass p (a+s • v) = 0
    rw [hx]
    exact sub_self _
  refine ⟨d,hd,?_⟩
  have hC : ContinuousAt (fun t : ℝ ↦ a+t • v+d) s :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.add continuousAt_const
  have hs : a+s • v+d = x := by
    change a+s • v+(x-(a+s • v)) = x
    rw [add_comm,sub_add_cancel]
  have hT : e.target ∈ 𝓝 (a+s • v+d) := by
    rw [hs]
    exact e.open_target.mem_nhds (e.map_source (mem_chart_source HC _))
  filter_upwards [hC hT] with t ht
  change e (totalClass p (a+t • v)) = a+t • v+d
  have heq : totalClass p (a+t • v+d) = totalClass p (a+t • v) := by
    change totalHom p (a+t • v+d) = totalHom p (a+t • v)
    rw [map_add]
    change totalClass p (a+t • v)+totalClass p d = totalClass p (a+t • v)
    rw [hd,add_zero]
  rw [← heq,← nativeChartInverse_is_totalClass p hp (nativeStraightRun p a v s) (a+t • v+d)]
  exact e.right_inv ht

/-- The actual velocity linear map sends the real unit to v. -/
def straightVelocity (v : CoverTotal) : ℝ →L[ℝ] CoverTotal :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

private theorem straightVelocity_apply (v : CoverTotal) (h : ℝ) :
    straightVelocity v h = h • v := rfl

theorem nativeStraightRun_smooth (p : ℝ) (hp : 0 < p) (a v : CoverTotal) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiff IR IT ∞ (nativeStraightRun p a v) := by
  letI := actualAddCircleChartedSpace p hp
  intro s
  obtain ⟨d,_,hnear⟩ := nativeStraightRun_chart_eventually_affine p hp a v s
  refine contMDiffAt_iff.mpr ⟨(continuous_nativeStraightRun p a v).continuousAt,?_⟩
  have hC : ContDiff ℝ ∞ (fun t : ℝ ↦ a+t • v+d) := by
    simp only [← straightVelocity_apply]
    exact (contDiff_const.add (straightVelocity v).contDiff).add contDiff_const
  exact (hC.contDiffAt.congr_of_eventuallyEq hnear).contDiffWithinAt

theorem nativeStraightRun_mfderiv (p : ℝ) (hp : 0 < p) (a v : CoverTotal) (s : ℝ) :
    letI := actualAddCircleChartedSpace p hp
    mfderiv IR IT (nativeStraightRun p a v) s = straightVelocity v := by
  letI := actualAddCircleChartedSpace p hp
  have hMD : MDifferentiableAt IR IT (nativeStraightRun p a v) s :=
    (nativeStraightRun_smooth p hp a v s).mdifferentiableAt (by simp)
  obtain ⟨d,_,hnear⟩ := nativeStraightRun_chart_eventually_affine p hp a v s
  have hRange : Set.range IR = (Set.univ : Set ℝ) := by simp [modelWithCornersSelf_coe]
  rw [mfderiv,if_pos hMD,hRange,fderivWithin_univ]
  change fderiv ℝ (writtenInExtChartAt IR IT s (nativeStraightRun p a v)) s = straightVelocity v
  rw [hnear.fderiv_eq]
  simp only [← straightVelocity_apply]
  exact (((straightVelocity v).hasFDerivAt.const_add a).add_const d).fderiv

private theorem coe_affine_add_period (p t a : ℝ) (n : ℤ) :
    ((a+(t+p)*(n : ℝ) : ℝ) : AddCircle p) = ((a+t*(n : ℝ) : ℝ) : AddCircle p) := by
  have he : a+(t+p)*(n : ℝ) = (a+t*(n : ℝ))+n • p := by
    rw [zsmul_eq_mul]
    ring
  rw [he,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]

/-- Literal periodicity on the actual quotient, for every integer
vertical/base slope. There is no claim of periodicity of the real lift. -/
theorem nativeStraightRun_integer_period
    (p : ℝ) (a : CoverTotal) (n m r : ℤ) (s : ℝ) :
    nativeStraightRun p a ((n : ℝ),(m : ℝ),(r : ℝ)) (s+p) =
      nativeStraightRun p a ((n : ℝ),(m : ℝ),(r : ℝ)) s := by
  apply Prod.ext
  · exact coe_affine_add_period p s a.1 n
  · exact Prod.ext (coe_affine_add_period p s a.2.1 m) (coe_affine_add_period p s a.2.2 r)

theorem nativeVerticalRun_is_actual_orbit (p : ℝ) (a : CoverTotal) (s : ℝ) :
    nativeStraightRun p a (1,0,0) s =
      ((s : AddCircle p)+(totalClass p a).1,(totalClass p a).2) := by
  apply Prod.ext
  · change ((a.1+s*1 : ℝ) : AddCircle p) = _
    rw [mul_one,AddCircle.coe_add,add_comm]
    rfl
  · apply Prod.ext
    · change ((a.2.1+s*0 : ℝ) : AddCircle p) = _
      rw [mul_zero,add_zero]
      rfl
    · change ((a.2.2+s*0 : ℝ) : AddCircle p) = _
      rw [mul_zero,add_zero]
      rfl

/-- A horizontal lift for the winding-pulled-back form, prescribed by
its actual initial quotient point and integer base winding. -/
def liftedWinding (p : ℝ) (k l : ℤ) (a : CoverTotal) (m r : ℤ) : ℝ → Total p :=
  nativeStraightRun p a (((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)),(m : ℝ),(r : ℝ))

/-- The constructed horizontal run has the prescribed literal base path,
whose coordinates are unchanged by the fiber slope. -/
theorem liftedWinding_projects (p : ℝ) (k l : ℤ) (a : CoverTotal) (m r : ℤ) (s : ℝ) :
    (liftedWinding p k l a m r s).2 =
      (nativeStraightRun p a (0,(m : ℝ),(r : ℝ)) s).2 := rfl

theorem liftedWinding_period (p : ℝ) (k l : ℤ) (a : CoverTotal) (m r : ℤ) (s : ℝ) :
    liftedWinding p k l a m r (s+p) = liftedWinding p k l a m r s := by
  simpa only [liftedWinding,Int.cast_add,Int.cast_mul] using
    nativeStraightRun_integer_period p a (k*m+l*r) m r s

/-- The actual inverse winding sends this horizontal run to the straight
constant-fiber lift. The initial fiber is shifted by the winding of the
actual base starting point, not replaced by an ad hoc real angle. -/
theorem inverseWinding_on_liftedWinding (p : ℝ) (k l : ℤ) (a : CoverTotal) (m r : ℤ) (s : ℝ) :
    (windingGaugeHomeomorph p k l).symm (liftedWinding p k l a m r s) =
      nativeStraightRun p (inverseLiftDerivative k l a) (0,(m : ℝ),(r : ℝ)) s := by
  unfold liftedWinding nativeStraightRun
  rw [windingGauge_inverse_on_actual_coordinates]
  apply congrArg (totalClass p)
  apply Prod.ext
  · change a.1+s*((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)) -
        ((k : ℝ)*(a.2.1+s*(m : ℝ))+(l : ℝ)*(a.2.2+s*(r : ℝ))) =
      a.1-((k : ℝ)*a.2.1+(l : ℝ)*a.2.2)+s*0
    ring
  · rfl

/-- The Riemann sum with one sample per interval. Its identity below
requires no mesh or tag restrictions because the evaluated integrand is
constant, so in particular it applies to every genuine tagged partition. -/
def angularTaggedSum (f : ℝ → ℝ) (nodes tags : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, f (tags i)*(nodes (i+1)-nodes i)

private theorem angularTaggedSum_const (c : ℝ) (nodes tags : ℕ → ℝ) (N : ℕ) :
    angularTaggedSum (fun _ ↦ c) nodes tags N = c*(nodes N-nodes 0) := by
  induction N with
  | zero => simp [angularTaggedSum]
  | succ N ih =>
    unfold angularTaggedSum at ih ⊢
    rw [Finset.sum_range_succ,ih]
    ring

/-- Evaluate a genuine native one-form on the actual tangent of a curve,
using the unit of the real parameter, not a derivative of a guessed lift. -/
def nativeCurveRate (p : ℝ) (hp : 0 < p) (A : NativeSmoothOne p hp)
    (γ : ℝ → Total p) (s : ℝ) : ℝ := by
  letI := actualAddCircleChartedSpace p hp
  exact A.val (γ s) (mfderiv IR IT γ s (1 : ℝ))

theorem coordinateNativeOne_straight_run_rate (p : ℝ) (hp : 0 < p) (c : Cov)
    (a v : CoverTotal) (s : ℝ) :
    nativeCurveRate p hp (coordinateNativeOne p hp c) (nativeStraightRun p a v) s = c v := by
  letI := actualAddCircleChartedSpace p hp
  change coordinateOneField p hp c (nativeStraightRun p a v s)
    (mfderiv IR IT (nativeStraightRun p a v) s (1 : ℝ)) = c v
  rw [nativeStraightRun_mfderiv p hp a v s,coordinateOneField_in_preferred_tangent]
  change (c : CoverTotal → ℝ) (straightVelocity v (1 : ℝ)) = (c : CoverTotal → ℝ) v
  rw [straightVelocity_apply,one_smul]

/-- Every actual vertical-orbit Riemann sum over one period is p, with
the normalization dt(X#)=1 in the real phase coordinate. -/
theorem angularForm_actual_vertical_period (p : ℝ) (hp : 0 < p) (a : CoverTotal)
    (nodes tags : ℕ → ℝ) (N : ℕ) (h0 : nodes 0 = 0) (hN : nodes N = p) :
    angularTaggedSum (nativeCurveRate p hp (fiberAngularForm p hp)
      (fun s : ℝ ↦ ((s : AddCircle p)+(totalClass p a).1,(totalClass p a).2))) nodes tags N = p := by
  rw [← funext (nativeVerticalRun_is_actual_orbit p a)]
  have hf : nativeCurveRate p hp (fiberAngularForm p hp) (nativeStraightRun p a (1,0,0)) =
      fun _ ↦ (1 : ℝ) := by
    funext s
    exact coordinateNativeOne_straight_run_rate p hp fiberCovector a (1,0,0) s
  rw [hf,angularTaggedSum_const,hN,h0,sub_zero,one_mul]

/-- The precise signed integral values of (φ⁻¹)*dt on the two constant
fiber coordinate lifts, generalized to any base winding (m,r). -/
theorem inverseWinding_form_period_on_constant_fiber_run
    (p : ℝ) (hp : 0 < p) (k l m r : ℤ) (a : CoverTotal) (nodes tags : ℕ → ℝ) (N : ℕ)
    (h0 : nodes 0 = 0) (hN : nodes N = p) :
    angularTaggedSum (nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l)
      (nativeStraightRun p a (0,(m : ℝ),(r : ℝ)))) nodes tags N =
        -((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ))*p := by
  rw [inverseWinding_global_angular_identity]
  have hf : nativeCurveRate p hp
      (coordinateNativeOne p hp (fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector)))
      (nativeStraightRun p a (0,(m : ℝ),(r : ℝ))) =
      fun _ ↦ -((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)) := by
    funext s
    rw [coordinateNativeOne_straight_run_rate]
    change 0-((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)) = _
    rw [zero_sub]
  rw [hf,angularTaggedSum_const,hN,h0,sub_zero]

/-- In the same actual product atlas the tilted horizontal lifts are
genuinely annihilated by the native pulled-back smooth form. Their
periodic endpoints give trivial fiber displacement in the quotient. -/
theorem liftedWinding_horizontal_and_closed (p : ℝ) (hp : 0 < p) (k l : ℤ)
    (a : CoverTotal) (m r : ℤ) :
    (∀ s, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l)
      (liftedWinding p k l a m r) s = 0) ∧
      liftedWinding p k l a m r p = liftedWinding p k l a m r 0 := by
  refine ⟨?_,?_⟩
  · intro s
    rw [liftedWinding,inverseWinding_global_angular_identity,coordinateNativeOne_straight_run_rate]
    change ((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ))-
      ((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)) = 0
    exact sub_self _
  · simpa only [zero_add] using liftedWinding_period p k l a m r 0

/-- The *real* vertical displacement of the chosen horizontal lift over one
period before quotienting. It need not vanish, unlike the actual circle
endpoint displacement in the previous theorem. -/
theorem liftedWinding_real_vertical_displacement (p : ℝ) (k l : ℤ)
    (a : CoverTotal) (m r : ℤ) :
    let v : CoverTotal := (((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ)),(m : ℝ),(r : ℝ))
    (a+p • v).1-(a+0 • v).1 = ((k : ℝ)*(m : ℝ)+(l : ℝ)*(r : ℝ))*p := by
  dsimp
  simp only [zero_smul,add_zero]
  ring

#print axioms nativeStraightRun_chart_eventually_affine
#print axioms nativeStraightRun_mfderiv
#print axioms nativeStraightRun_integer_period
#print axioms nativeVerticalRun_is_actual_orbit
#print axioms liftedWinding_projects
#print axioms inverseWinding_on_liftedWinding
#print axioms angularForm_actual_vertical_period
#print axioms inverseWinding_form_period_on_constant_fiber_run
#print axioms liftedWinding_horizontal_and_closed
#print axioms liftedWinding_real_vertical_displacement
end CannasHarness.Chapter25ActualTorusAngularPeriods
