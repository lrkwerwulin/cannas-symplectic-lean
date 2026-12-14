import CannasHarness.Chapter11HoferActualSeparatedMarksContactDensity
import CannasHarness.Chapter30MarkedEndpointFTC

/-! Signed contact action of the literal deriv-based reparametrized
angular trace via the existing exact native signed mesh FTC. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11HoferActualAngularAction
open Set Filter
open scoped Topology
open Ch11HoferActualSeparatedMarks
open Cannas.ActualCoisotropicAffine

theorem actual_hofer_boundary_angle_continuous : Continuous actualHoferBoundaryAngle :=
  continuous_iff_continuousAt.2 fun t => (actual_hofer_boundary_angle_actual_derivative t).continuousAt

theorem actual_hofer_boundary_point_continuous {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) :
    Continuous (actualHoferReparametrizedBoundaryPoint ρ u η) :=
  continuous_iff_continuousAt.2 fun t =>
    (actual_hofer_reparametrized_boundary_velocity_is_actual h0 h1 hu t).continuousAt

theorem actual_hofer_boundary_velocity_continuous {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) :
    Continuous (actualHoferReparametrizedBoundaryVelocity ρ u η) := by
  let d := fun t : ℝ => actualHoferMobiusDenominator ρ u (actualHoferBoundaryAngle t)
  have hd : Continuous d := continuous_const.sub
    (continuous_const.mul actual_hofer_boundary_angle_continuous)
  have hN (t : ℝ) : d t ≠ 0 := actual_hofer_fraction_denominator_ne_zero h0 h1 hu
    (actual_hofer_boundary_angle_on_true_circle t)
  have hD : Continuous (fun t : ℝ =>
      actualHoferBoundaryFractionComplexDerivative ρ u η (actualHoferBoundaryAngle t)) :=
    continuous_const.mul (continuous_const.div (hd.pow 2) fun t => pow_ne_zero 2 (hN t))
  exact hD.mul (actual_hofer_boundary_angle_continuous.mul continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_hofer_same_reparametrized_contact_density_is_continuous
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {u η : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (f : ℂ → E) (Df : ℂ → ℂ →L[ℝ] E) (α : E → E →L[ℝ] ℝ)
    (hD : ∀ z ∈ actualHoferSourceCircle, HasFDerivAt f (Df z) z)
    (hDc : ContinuousOn Df actualHoferSourceCircle)
    (hAc : ContinuousOn (fun z => α (f z)) actualHoferSourceCircle) :
    Continuous (actualHoferReparametrizedContactDensity f α ρ u η) := by
  let q := actualHoferReparametrizedBoundaryPoint ρ u η
  let v := actualHoferReparametrizedBoundaryVelocity ρ u η
  have hQ : Continuous q := actual_hofer_boundary_point_continuous h0 h1 hu
  have hV : Continuous v := actual_hofer_boundary_velocity_continuous h0 h1 hu
  have hq (t : ℝ) : q t ∈ actualHoferSourceCircle :=
    actual_hofer_boundary_fraction_maps_true_circle h0 h1 hu hη
      (actual_hofer_boundary_angle_on_true_circle t)
  have hMap : MapsTo q univ actualHoferSourceCircle := fun t _ => hq t
  have hDq : Continuous (fun t => Df (q t)) :=
    continuousOn_univ.mp (hDc.comp hQ.continuousOn hMap)
  have hAq : Continuous (fun t => α (f (q t))) :=
    continuousOn_univ.mp (hAc.comp hQ.continuousOn hMap)
  have hEq : actualHoferReparametrizedContactDensity f α ρ u η =
      fun t => α (f (q t)) (Df (q t) (v t)) := by
    funext t
    have h := (hD (q t) (hq t)).comp_hasDerivAt t
      (actual_hofer_reparametrized_boundary_velocity_is_actual h0 h1 hu t)
    change actualHoferReparametrizedContactDensity f α ρ u η t = _
    unfold actualHoferReparametrizedContactDensity
    rw [h.deriv]
  rw [hEq]
  exact hAq.clm_apply (hDq.clm_apply hV)

/-- The true signed Riemann action of the actual pullback to the
radian parameter, defined by the accepted genuine equal-mesh limit. -/
def actualHoferReparametrizedNativeAction
    (f : ℂ → E) (α : E → E →L[ℝ] ℝ) (ρ : ℝ) (u η : ℂ) (a b : ℝ) : ℝ :=
  markedEndpointIntegral (actualHoferReparametrizedContactDensity f α ρ u η) a b

theorem actual_hofer_native_action_variable_endpoint_FTC
    (f : ℂ → E) (α : E → E →L[ℝ] ℝ) (ρ : ℝ) (u η : ℂ)
    (hc : Continuous (actualHoferReparametrizedContactDensity f α ρ u η))
    (a t : ℝ) :
    HasDerivAt (actualHoferReparametrizedNativeAction f α ρ u η a)
      (actualHoferReparametrizedContactDensity f α ρ u η t) t := by
  let s := Icc (min a t-1) (max a t+1)
  have ha : a ∈ s :=
    ⟨by linarith only [min_le_left a t],
      by linarith only [le_max_left a t]⟩
  have ht : t ∈ s :=
    ⟨by linarith only [min_le_right a t],
      by linarith only [le_max_right a t]⟩
  have hs : s ∈ 𝓝 t := Icc_mem_nhds
    (by linarith only [min_le_right a t]) (by linarith only [le_max_right a t])
  exact (marked_endpoint_integral_hasDerivWithinAt isCompact_Icc (convex_Icc _ _)
    hc.continuousOn ha ht).hasDerivAt hs

theorem actual_hofer_native_action_has_orientation_reversal
    (f : ℂ → E) (α : E → E →L[ℝ] ℝ) (ρ : ℝ) (u η : ℂ)
    (hc : Continuous (actualHoferReparametrizedContactDensity f α ρ u η))
    (a b : ℝ) :
    actualHoferReparametrizedNativeAction f α ρ u η b a =
      -actualHoferReparametrizedNativeAction f α ρ u η a b := by
  have ha : a ∈ Icc (min a b) (max a b) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hb : b ∈ Icc (min a b) (max a b) := ⟨min_le_right _ _,le_max_right _ _⟩
  exact marked_endpoint_integral_reverse isCompact_Icc (convex_Icc _ _)
    hc.continuousOn ha hb

theorem actual_hofer_native_action_bound_of_actual_density
    (f : ℂ → E) (α : E → E →L[ℝ] ℝ) (ρ : ℝ) (u η : ℂ)
    (hc : Continuous (actualHoferReparametrizedContactDensity f α ρ u η))
    (a b K : ℝ)
    (hK : ∀ t ∈ Icc (min a b) (max a b),
      |actualHoferReparametrizedContactDensity f α ρ u η t| ≤ K) :
    |actualHoferReparametrizedNativeAction f α ρ u η a b| ≤ K * |b-a| := by
  let s := Icc (min a b) (max a b)
  have ha : a ∈ s := ⟨min_le_left _ _,le_max_left _ _⟩
  have hb : b ∈ s := ⟨min_le_right _ _,le_max_right _ _⟩
  let d := actualHoferReparametrizedContactDensity f α ρ u η
  let I := actualHoferReparametrizedNativeAction f α ρ u η
  have hFTC (t : ℝ) (_ht : t ∈ s) : HasDerivWithinAt (I a) (d t) s t :=
    (actual_hofer_native_action_variable_endpoint_FTC f α ρ u η hc a t).hasDerivWithinAt
  have hB (t : ℝ) (ht : t ∈ s) : ‖d t‖ ≤ K := by
    rw [Real.norm_eq_abs]
    exact hK t ht
  have hbnd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := d)
    hFTC (C := K) hB (convex_Icc _ _) ha hb
  have hSelf : I a a = 0 := marked_endpoint_integral_self d a
  simp only [hSelf,sub_zero,Real.norm_eq_abs] at hbnd
  exact hbnd

#print axioms actual_hofer_boundary_point_continuous
#print axioms actual_hofer_boundary_velocity_continuous
#print axioms actual_hofer_same_reparametrized_contact_density_is_continuous
#print axioms actual_hofer_native_action_variable_endpoint_FTC
#print axioms actual_hofer_native_action_has_orientation_reversal
#print axioms actual_hofer_native_action_bound_of_actual_density

end CannasHarness.Smooth.Ch11HoferActualAngularAction
