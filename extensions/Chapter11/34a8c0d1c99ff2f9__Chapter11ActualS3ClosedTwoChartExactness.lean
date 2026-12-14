import CannasHarness.Chapter11ActualS3CoordinateDOneSquared
import CannasHarness.Chapter11ActualS3RadialTwoPrimitive
import CannasHarness.Chapter11ActualS3OverlapPotentialExists
import CannasHarness.Chapter11ActualS3StockExpPlateau

/-! Exactness for literal closed two-form data in the two genuine
stereographic charts of the same unit S³. Local primitives, the
punctured-overlap potential, and the cutoff are constructed, not
assumed. This is an exact statement about compatible coordinate
forms on the fixed full atlas, not an intrinsic tangent-bundle or
quotient-cohomology construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Ch11ActualS3RadialTwo Ch11ActualS3Stereo
open Set Filter Function
open scoped ContDiff Topology

structure ActualSmoothClosedTwoChartData
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (Ω₁ Ω₂ : X → AltTwo) : Prop where
  first_smooth : ContDiff ℝ ∞ Ω₁
  second_smooth : ContDiff ℝ ∞ Ω₂
  first_closed : ∀ x, actualCoordinateExteriorTwo Ω₁ x = 0
  second_closed : ∀ y, actualCoordinateExteriorTwo Ω₂ y = 0
  true_overlap : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂

def actual_closed_s3_two_chart_primitive_no_auxiliary_inputs
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {Ω₁ Ω₂ : X → AltTwo} (hΩ : ActualSmoothClosedTwoChartData s hs ht Ω₁ Ω₂) :
    ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂ := by
  let A := actualRadialTwoPrimitive Ω₁ 0
  let B := actualRadialTwoPrimitive Ω₂ 0
  have hA : ContDiff ℝ ∞ A := actual_radial_two_primitive_smooth hΩ.first_smooth 0
  have hB : ContDiff ℝ ∞ B := actual_radial_two_primitive_smooth hΩ.second_smooth 0
  have hAN : ∀ x, actualCoordinateExterior A x = Ω₁ x :=
    actual_radial_two_primitive_exterior hΩ.first_smooth hΩ.first_closed 0
  have hBS : ∀ y, actualCoordinateExterior B y = Ω₂ y :=
    actual_radial_two_primitive_exterior hΩ.second_smooth hΩ.second_closed 0
  have hP := actual_same_s3_primitive_difference_has_genuine_puncture_potential
    s hs ht hA hB hAN hBS hΩ.true_overlap
  exact actual_s3_two_pole_gluing_with_stock_cutoff s hs ht
    (Classical.choose_spec hP).1 hA hB hAN hBS (Classical.choose_spec hP).2

theorem actual_primitive_chart_pair_eqOn_true_puncture
    {s : ℝ} {hs : s^2 = 1} {ht : (-s)^2 = 1}
    {Ω₁ Ω₂ : X → AltTwo} (P : ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂) :
    EqOn P.first
      (actualCoordinatePullOne (actualStereoSwitch s hs ht : X → X) P.second)
      ({0}ᶜ : Set X) := by
  intro x hx
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  have hxa : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hpa : p ∈ a.source := a.symm.map_source hxa
  have hxt : x ∈ (a.symm.trans b).source := by
    rw [show (a.symm.trans b).source = ({0}ᶜ : Set X) from actual_stereo_transition_source s hs ht]
    exact hx
  have hpb : p ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source] at hxt
    exact hxt.2
  have hax : a p = x := a.right_inv hxa
  have hp := P.same_sphere_overlap p hpa hpb
  change P.first (a p) = (P.second (b p)).comp
    (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (a p)) at hp
  rw [hax] at hp
  exact hp

theorem actual_primitive_chart_pair_exterior_pulls_back_on_true_puncture
    {s : ℝ} {hs : s^2 = 1} {ht : (-s)^2 = 1}
    {Ω₁ Ω₂ : X → AltTwo} (P : ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂)
    {x : X} (hx : x ≠ 0) :
    actualCoordinateExterior P.first x =
      actualCoordinatePullTwo (actualStereoSwitch s hs ht : X → X)
        (actualCoordinateExterior P.second) x := by
  let e : X → X := actualStereoSwitch s hs ht
  let Q : X → Cov := actualCoordinatePullOne e P.second
  have hq : (covToActualOne ∘ P.first) =ᶠ[𝓝 x] (covToActualOne ∘ Q) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}ᶜ : Set X) from hx)] with y hy
    exact congrArg (fun v : Cov => covToActualOne v)
      (actual_primitive_chart_pair_eqOn_true_puncture P hy)
  have he : ContDiffAt ℝ 2 e x :=
    contDiffAt_infty.1 (actual_stereo_switch_contDiffAt s hs ht hx) 2
  have hB : DifferentiableAt ℝ P.second (e x) :=
    P.second_smooth.differentiable (by simp) _
  calc
    _ = actualCoordinateExterior Q x := by
      simp only [actualCoordinateExterior,hq.fderiv_eq]
    _ = _ := actual_coordinate_exterior_pull_one he hB

theorem actual_primitive_chart_pair_forces_true_two_form_agreement
    {s : ℝ} {hs : s^2 = 1} {ht : (-s)^2 = 1}
    {Ω₁ Ω₂ : X → AltTwo} (P : ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂) :
    actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂ := by
  intro p hpa hpb u
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let e := actualStereoSwitch s hs ht
  have hInv : a.symm (a p) = p := a.left_inv hpa
  have hsource : a p ∈ e.source := by
    change a p ∈ (a.symm.trans b).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨a.map_source hpa,?_⟩
    change a.symm (a p) ∈ b.source
    rwa [hInv]
  have hx : a p ≠ 0 := by
    change a p ∈ ({0}ᶜ : Set X)
    rw [← actual_stereo_transition_source s hs ht]
    exact hsource
  have he : e (a p) = b p := by
    change b (a.symm (a p)) = b p
    rw [hInv]
  have hh := congrArg (fun D : AltTwo => D u)
    (actual_primitive_chart_pair_exterior_pulls_back_on_true_puncture P hx)
  change actualCoordinateExterior P.first (a p) u =
    actualCoordinateExterior P.second (e (a p))
      (fun i => fderiv ℝ (e : X → X) (a p) (u i)) at hh
  rw [he,P.first_exterior,P.second_exterior] at hh
  exact hh

theorem actual_primitive_chart_pair_has_smooth_closed_two_chart_data
    {s : ℝ} {hs : s^2 = 1} {ht : (-s)^2 = 1}
    {Ω₁ Ω₂ : X → AltTwo} (P : ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂) :
    ActualSmoothClosedTwoChartData s hs ht Ω₁ Ω₂ := by
  have h₁ : actualCoordinateExterior P.first = Ω₁ := funext P.first_exterior
  have h₂ : actualCoordinateExterior P.second = Ω₂ := funext P.second_exterior
  refine ⟨?_,?_,?_,?_,actual_primitive_chart_pair_forces_true_two_form_agreement P⟩
  · rw [← h₁]
    exact actual_coordinate_exterior_one_is_smooth P.first_smooth
  · rw [← h₂]
    exact actual_coordinate_exterior_one_is_smooth P.second_smooth
  · rw [← h₁]
    exact actual_coordinate_exterior_one_is_closed P.first_smooth
  · rw [← h₂]
    exact actual_coordinate_exterior_one_is_closed P.second_smooth

theorem actual_s3_two_chart_exact_iff_smooth_closed_compatible
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (Ω₁ Ω₂ : X → AltTwo) :
    Nonempty (ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂) ↔
      ActualSmoothClosedTwoChartData s hs ht Ω₁ Ω₂ :=
  ⟨fun ⟨P⟩ => actual_primitive_chart_pair_has_smooth_closed_two_chart_data P,
    fun h => ⟨actual_closed_s3_two_chart_primitive_no_auxiliary_inputs s hs ht h⟩⟩

#print axioms actual_closed_s3_two_chart_primitive_no_auxiliary_inputs
#print axioms actual_primitive_chart_pair_eqOn_true_puncture
#print axioms actual_primitive_chart_pair_exterior_pulls_back_on_true_puncture
#print axioms actual_primitive_chart_pair_forces_true_two_form_agreement
#print axioms actual_primitive_chart_pair_has_smooth_closed_two_chart_data
#print axioms actual_s3_two_chart_exact_iff_smooth_closed_compatible
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
