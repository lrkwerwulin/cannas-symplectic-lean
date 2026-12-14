import CannasHarness.Chapter25ActualTorusAngularPeriods
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.LocallyConstant.Basic

/-! Native uniqueness of horizontal lifts on the genuine circle-over-torus
product of §25.5. This does not assume a global real angle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter25ActualTorusHorizontalLiftUniqueness
open Chapter25ActualTorusWindingGauge Chapter25ActualTorusWindingNative
open Chapter25ActualTorusGlobalAngularForm Chapter25ActualTorusAngularPeriods
open Smooth.Chapter23NativeAddCircleAtlas

local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IB" => (ModelWithCorners.prod IR IR)
local notation "IT" => (ModelWithCorners.prod IR IB)

/-- Zero native circle velocity makes the path locally constant without a
global lift. The ordinary mean value theorem is applied only after the
actual preferred extended circle chart has been shown to contain the
path in a genuine open, convex real neighborhood. -/
theorem circlePath_eventually_constant_on_interior
    (p : ℝ) (hp : 0 < p) (u v : ℝ) (γ : ℝ → AddCircle p) :
    letI := actualAddCircleChartedSpace p hp
    (∀ t ∈ Ioo u v, MDifferentiableAt IR IR γ t) →
    (∀ t ∈ Ioo u v, mfderiv IR IR γ t (1 : ℝ) = 0) →
    ∀ t ∈ Ioo u v, ∀ᶠ s in 𝓝 t, γ s = γ t := by
  letI := actualAddCircleChartedSpace p hp
  letI : IsManifold IR ∞ (AddCircle p) := actualAddCircle_isManifold p hp
  intro hD hZ t ht
  let e := extChartAt IR (γ t)
  let U := Ioo u v ∩ γ ⁻¹' e.source
  have hU : U ∈ 𝓝 t :=
    inter_mem (isOpen_Ioo.mem_nhds ht) ((hD t ht).continuousAt (extChartAt_source_mem_nhds (γ t)))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hU
  have hBallCenter : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
  have hChartDiff (s : ℝ) (hs : s ∈ Metric.ball t ε) : MDifferentiableAt IR IR e (γ s) := by
    have hp' : γ s ∈ e.source := (he hs).2
    exact mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hp')
  have hD' : DifferentiableOn ℝ (e ∘ γ) (Metric.ball t ε) :=
    fun s hs ↦ ((hChartDiff s hs).comp s (hD s (he hs).1)).differentiableAt.differentiableWithinAt
  have hZ' : (Metric.ball t ε).EqOn (fderiv ℝ (e ∘ γ)) 0 := by
    intro s hs
    have hh : mfderiv IR IR γ s = 0 :=
      ContinuousLinearMap.ext_ring (hZ s (he hs).1)
    change fderiv ℝ (e ∘ γ) s = 0
    rw [← mfderiv_eq_fderiv, mfderiv_comp s (hChartDiff s hs) (hD s (he hs).1),
      hh, ContinuousLinearMap.comp_zero]
  filter_upwards [Metric.isOpen_ball.mem_nhds hBallCenter] with s hs
  exact e.injOn (he hs).2 (he hBallCenter).2
    (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball t ε).isPreconnected
      hD' hZ' hs hBallCenter)

/-- A curve that is only continuous at the two endpoints and
differentiable on the open interval is still constant on the closed
interval when its native circle derivative vanishes on the interior. -/
theorem circlePath_constant_on_closed_interval
    (p : ℝ) (hp : 0 < p) (u v : ℝ) (huv : u < v) (γ : ℝ → AddCircle p) :
    letI := actualAddCircleChartedSpace p hp
    ContinuousOn γ (Icc u v) →
    (∀ t ∈ Ioo u v, MDifferentiableAt IR IR γ t) →
    (∀ t ∈ Ioo u v, mfderiv IR IR γ t (1 : ℝ) = 0) →
    ∀ t ∈ Icc u v, γ t = γ u := by
  letI := actualAddCircleChartedSpace p hp
  letI : Fact (0 < p) := ⟨hp⟩
  intro hC hD hZ
  let x : Ioo u v := ⟨(u+v)/2, by constructor <;> linarith⟩
  let g : Ioo u v → AddCircle p := fun s ↦ γ s
  letI : PreconnectedSpace (Ioo u v) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo u v).isPreconnected
  have hLoc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq _).2 (by
    intro s
    exact continuous_subtype_val.continuousAt.eventually
      (circlePath_eventually_constant_on_interior p hp u v γ hD hZ s s.2))
  have hh : Ioo u v ⊆ Icc u v ∩ γ ⁻¹' {g x} := by
    intro t ht
    exact ⟨Ioo_subset_Icc_self ht, hLoc.apply_eq_of_preconnectedSpace (⟨t,ht⟩ : Ioo u v) x⟩
  have hClosed : IsClosed (Icc u v ∩ γ ⁻¹' {g x}) :=
    hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hExt : Icc u v ⊆ Icc u v ∩ γ ⁻¹' {g x} := by
    intro t ht
    apply hClosed.closure_subset_iff.mpr hh
    rwa [closure_Ioo huv.ne]
  intro t ht
  have ht' : γ t = g x := (hExt ht).2
  have hu' : γ u = g x := (hExt ⟨le_rfl,huv.le⟩).2
  exact ht'.trans hu'.symm

/-- After inverse gauge, the actual fiber component has real native
velocity equal to the actual pulled-back smooth angular form on the
original curve. The derivative is that of native Prod.fst composed
with the true inverse winding, not a local substitute map. -/
theorem inverseWinding_fiber_velocity_eq_native_rate (p : ℝ) (hp : 0 < p)
    (k l : ℤ) (γ : ℝ → Total p) (t : ℝ) :
    letI := actualAddCircleChartedSpace p hp
    MDifferentiableAt IR IT γ t →
    mfderiv IR IR (fun s ↦ ((windingGaugeHomeomorph p k l).symm (γ s)).1) t (1 : ℝ) =
      nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ t := by
  letI := actualAddCircleChartedSpace p hp
  intro hg
  let F := ((windingGaugeHomeomorph p k l).symm : Total p → Total p)
  have hF : MDifferentiableAt IT IT F (γ t) :=
    (actualWindingGauge_inverse_nativeSmooth p hp k l (γ t)).mdifferentiableAt (by simp)
  have hβ : MDifferentiableAt IR IT (F ∘ γ) t := hF.comp t hg
  have hπ : MDifferentiableAt IT IR (@Prod.fst (AddCircle p) (Base p)) (F (γ t)) :=
    mdifferentiableAt_fst
  change mfderiv IR IR (@Prod.fst (AddCircle p) (Base p) ∘ (F ∘ γ)) t (1 : ℝ) = _
  rw [mfderiv_comp_apply t hπ hβ, mfderiv_fst, mfderiv_comp_apply t hF hg]
  change fiberCovector (mfderiv IT IT F (γ t) (mfderiv IR IT γ t (1 : ℝ))) =
    coordinateOneField p hp fiberCovector (F (γ t))
      (mfderiv IT IT F (γ t) (mfderiv IR IT γ t (1 : ℝ)))
  rw [coordinateOneField_in_preferred_tangent]
  rfl

/-- The actual inverse-gauge fiber is constant on the entire closed
interval for any native C¹ horizontal lift on that interval. Only
interior derivatives are needed; endpoints are not assumed to extend
smoothly across either end. -/
theorem inverseWinding_fiber_const_on_horizontal_interval
    (p : ℝ) (hp : 0 < p) (k l : ℤ) (u v : ℝ) (huv : u < v) (γ : ℝ → Total p) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiffOn IR IT 1 γ (Icc u v) →
    (∀ t ∈ Ioo u v, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ t = 0) →
    ∀ t ∈ Icc u v, ((windingGaugeHomeomorph p k l).symm (γ t)).1 =
      ((windingGaugeHomeomorph p k l).symm (γ u)).1 := by
  letI := actualAddCircleChartedSpace p hp
  intro hC hH
  let F := ((windingGaugeHomeomorph p k l).symm : Total p → Total p)
  let ρ : ℝ → AddCircle p := fun t ↦ (F (γ t)).1
  have hρC : ContinuousOn ρ (Icc u v) :=
    (continuous_fst.comp (windingGaugeHomeomorph p k l).symm.continuous).comp_continuousOn
      hC.continuousOn
  have hG (t : ℝ) (ht : t ∈ Ioo u v) : MDifferentiableAt IR IT γ t :=
    ((hC.mono Ioo_subset_Icc_self).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  have hρD (t : ℝ) (ht : t ∈ Ioo u v) : MDifferentiableAt IR IR ρ t := by
    have hF : MDifferentiableAt IT IT F (γ t) :=
      (actualWindingGauge_inverse_nativeSmooth p hp k l (γ t)).mdifferentiableAt (by simp)
    exact (hF.comp t (hG t ht)).fst
  have hρZ (t : ℝ) (ht : t ∈ Ioo u v) : mfderiv IR IR ρ t (1 : ℝ) = 0 :=
    (inverseWinding_fiber_velocity_eq_native_rate p hp k l γ t (hG t ht)).trans (hH t ht)
  exact circlePath_constant_on_closed_interval p hp u v huv ρ hρC hρD hρZ

/-- Any two native C¹ horizontal lifts in this actual bundle over the
same base path, on the indicated interval, agree there if their initial
points agree. The assertion is equality on the interval, not any
claim about arbitrary chosen values outside it. -/
theorem actual_sameStart_horizontal_lifts_unique_on
    (p : ℝ) (hp : 0 < p) (k l : ℤ) (u v : ℝ) (huv : u < v)
    (γ₁ γ₂ : ℝ → Total p) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiffOn IR IT 1 γ₁ (Icc u v) →
    ContMDiffOn IR IT 1 γ₂ (Icc u v) →
    (∀ t ∈ Ioo u v, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ₁ t = 0) →
    (∀ t ∈ Ioo u v, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ₂ t = 0) →
    (∀ t ∈ Icc u v, (γ₁ t).2 = (γ₂ t).2) →
    γ₁ u = γ₂ u →
    Set.EqOn γ₁ γ₂ (Icc u v) := by
  letI := actualAddCircleChartedSpace p hp
  intro hC₁ hC₂ hH₁ hH₂ hBase hStart t ht
  let F := (windingGaugeHomeomorph p k l).symm
  have hf₁ := inverseWinding_fiber_const_on_horizontal_interval p hp k l u v huv γ₁ hC₁ hH₁ t ht
  have hf₂ := inverseWinding_fiber_const_on_horizontal_interval p hp k l u v huv γ₂ hC₂ hH₂ t ht
  have h0 : (F (γ₁ u)).1 = (F (γ₂ u)).1 := congrArg (fun y : Total p ↦ (F y).1) hStart
  apply F.injective
  apply Prod.ext
  · exact hf₁.trans (h0.trans hf₂.symm)
  · exact hBase t ht

/-- Actual uniqueness for the original affine base winding with specified
start. The reference curve is the previously proved smooth, horizontal
lift on exactly the same quotient bundle. -/
theorem actual_affine_base_winding_lift_unique
    (p : ℝ) (hp : 0 < p) (k l : ℤ) (a : CoverTotal) (m r : ℤ) (γ : ℝ → Total p) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiffOn IR IT 1 γ (Icc 0 p) →
    (∀ t ∈ Ioo 0 p, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ t = 0) →
    (∀ t ∈ Icc 0 p, (γ t).2 = (nativeStraightRun p a (0,(m : ℝ),(r : ℝ)) t).2) →
    γ 0 = totalClass p a →
    Set.EqOn γ (liftedWinding p k l a m r) (Icc 0 p) := by
  letI := actualAddCircleChartedSpace p hp
  intro hC hH hB hStart
  have hRef : ContMDiff IR IT ∞ (liftedWinding p k l a m r) :=
    nativeStraightRun_smooth p hp a _
  have hRef₁ : ContMDiff IR IT 1 (liftedWinding p k l a m r) := hRef.of_le (by simp)
  have hBase (t : ℝ) (ht : t ∈ Icc 0 p) : (γ t).2 = (liftedWinding p k l a m r t).2 :=
    (hB t ht).trans (liftedWinding_projects p k l a m r t).symm
  have hInit : liftedWinding p k l a m r 0 = totalClass p a := by
    simp only [liftedWinding,nativeStraightRun,zero_smul,add_zero]
  exact actual_sameStart_horizontal_lifts_unique_on p hp k l 0 p hp γ
    (liftedWinding p k l a m r) hC hRef₁.contMDiffOn hH
    (fun t _ ↦ (liftedWinding_horizontal_and_closed p hp k l a m r).1 t)
    hBase (hStart.trans hInit.symm)

/-- Hence the chosen lifted affine loop, not just an isolated
constructed test curve, returns any such lift to its starting point in
the genuine circle quotient. -/
theorem actual_affine_base_winding_lift_returns
    (p : ℝ) (hp : 0 < p) (k l : ℤ) (a : CoverTotal) (m r : ℤ) (γ : ℝ → Total p) :
    letI := actualAddCircleChartedSpace p hp
    ContMDiffOn IR IT 1 γ (Icc 0 p) →
    (∀ t ∈ Ioo 0 p, nativeCurveRate p hp (inverseWindingGlobalPullback p hp k l) γ t = 0) →
    (∀ t ∈ Icc 0 p, (γ t).2 = (nativeStraightRun p a (0,(m : ℝ),(r : ℝ)) t).2) →
    γ 0 = totalClass p a →
    γ p = γ 0 := by
  letI := actualAddCircleChartedSpace p hp
  intro hC hH hB hInit
  have hEq := actual_affine_base_winding_lift_unique p hp k l a m r γ hC hH hB hInit
  exact (hEq ⟨hp.le,le_rfl⟩).trans
    ((liftedWinding_horizontal_and_closed p hp k l a m r).2.trans
      (hEq ⟨le_rfl,hp.le⟩).symm)

#print axioms circlePath_eventually_constant_on_interior
#print axioms circlePath_constant_on_closed_interval
#print axioms inverseWinding_fiber_velocity_eq_native_rate
#print axioms inverseWinding_fiber_const_on_horizontal_interval
#print axioms actual_sameStart_horizontal_lifts_unique_on
#print axioms actual_affine_base_winding_lift_unique
#print axioms actual_affine_base_winding_lift_returns
end CannasHarness.Chapter25ActualTorusHorizontalLiftUniqueness
