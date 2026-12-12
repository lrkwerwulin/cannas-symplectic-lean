import CannasHarness.Chapter05ArclengthChartCompatibility
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasChiSmoothReturnRaw
open CannasHarness.Smooth
open Ch05OriginalChiSmoothFamily Ch05SmoothNativeMirrorReturn Ch05OriginalChiAnnulus
open Ch05OriginalChiCircle Ch05OriginalChiOrientation Ch05CanonicalInwardNormal
open Ch05ActualAnnulusPhase Ch05InwardChordHomeomorph Ch05CompactRayExit
open Ch05ContinuousSpecularReturn Ch05NativeArclengthCharts Ch05ArclengthChartCompatibility
open Ch05ArclengthReturnSmoothCharts Ch05NativeQuotientAnnulus
variable (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
variable (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
variable (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
variable (hId : BookOneTurnIdentification χ)
local notation "S" => originalInputPhase K hK hs χ hχ hb hu hp
local notation "R" => billiardReturnHomeomorph K hK hs χ hχ hb hu hp
local notation "A" => chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
local notation "c₀" => interiorPoint K hK.isClosed hs χ hb hu
local notation "hc₀" => interiorPoint_mem K hK.isClosed hs χ hb hu

include hχ hp in
theorem raw_true_normal_smooth_without_identification :
    ContDiff ℝ ∞ (fun a => inwardNormal K χ hb c₀ (originalBoundaryPoint K χ hb a)) :=
  original_normal_contDiff K hK hs χ hχ hb hu hp c₀ hc₀

theorem raw_true_input_is_inward (z : ℝ × ℝ) :
    (S z).1.1 ∈ frontier K ∧ ‖(S z).1.2‖ = 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ray (S z).1.1 (S z).1.2 δ ∈ interior K := (S z).2

theorem raw_literal_input_pair (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    (S z).1 = (χ z.1, z.2 • deriv χ z.1 + Real.sqrt (1 - z.2 ^ 2) •
      inwardNormal K χ hb c₀ (originalBoundaryPoint K χ hb z.1)) := by
  rw [originalInputPhase_pair, safeTangential_of_mem _ hz]

theorem raw_exact_original_inverse (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    S z = (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm
      ((z.1 : AddCircle (1 : ℝ)), ⟨z.2, hz⟩) :=
  originalInputPhase_eq_chi_inverse K hK hs χ hχ hb hu hp hId z hz

theorem raw_actual_velocity_smooth_no_identification (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => (S y).1.2) z :=
  originalInputPhase_velocity_contDiffAt K hK hs χ hχ hb hu hp z hz

include hId in
theorem raw_actual_time_point_smooth_original_coordinates (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => exitDuration K hK hs (S y)) z ∧
      ContDiffAt ℝ ∞ (fun y => exitPoint K hK hs (S y)) z :=
  original_chi_actual_collision_contDiffAt K hK hs χ hχ hb hu hp hId z hz

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
include hχ hb hu hp hId in
theorem raw_actual_forward_on_smooth_physical_family (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => (R (s y)).1) x :=
  actual_return_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos hvel

include hχ hb hu hp hId in
theorem raw_actual_inverse_on_smooth_physical_family (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => ((R).symm (s y)).1) x :=
  actual_inverse_return_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos hvel

include hId in
theorem raw_literal_both_physical_directions (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => (R (S y)).1) z ∧
      ContDiffAt ℝ ∞ (fun y => ((R).symm (S y)).1) z :=
  original_chi_both_physical_returns_smooth K hK hs χ hχ hb hu hp hId z hz

-- Native quotient charts, not assumed smooth manifold data.
theorem raw_native_chart_actual_inverse (cut : ℝ) (z : ℝ × ℝ)
    (hz : z.1 ∈ Ioo cut (cut + 1)) (hα : z.2 ∈ Ioo (-1 : ℝ) 1) :
    (arclengthChart cut).symm ((z.1 : AddCircle (1 : ℝ)), ⟨z.2, hα⟩) = z :=
  arclengthChart_inverse_value cut z hz hα

theorem raw_native_chart_overlap_smooth (a b : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart a).source) (ht : arclengthChart a z ∈ (arclengthChart b).target) :
    ContDiffAt ℝ ∞ (fun y => (arclengthChart b).symm (arclengthChart a y)) z :=
  actual_arclength_transition_contDiffAt a b z hz ht

theorem raw_native_chart_overlap_exact_derivative (a b : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart a).source) (ht : arclengthChart a z ∈ (arclengthChart b).target) :
    HasFDerivAt (fun y => (arclengthChart b).symm (arclengthChart a y))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
  actual_arclength_transition_derivative_id a b z hz ht

-- Both concrete actual maps, no smooth map/inverse/chart hypothesis.
theorem raw_literal_native_forward_smooth (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, z ∈ (arclengthChart (z.1 - 1 / 2)).source ∧
      A (arclengthChart (z.1 - 1 / 2) z) ∈ (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (fun y => (arclengthChart (a - 1 / 2)).symm (A (arclengthChart (z.1 - 1 / 2) y))) z :=
  actual_chi_return_smooth_in_native_charts K hK hs χ hχ hb hu hp hId z hz

theorem raw_literal_native_inverse_smooth (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, z ∈ (arclengthChart (z.1 - 1 / 2)).source ∧
      (A).symm (arclengthChart (z.1 - 1 / 2) z) ∈ (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (fun y => (arclengthChart (a - 1 / 2)).symm ((A).symm (arclengthChart (z.1 - 1 / 2) y))) z :=
  actual_chi_inverse_return_smooth_in_native_charts K hK hs χ hχ hb hu hp hId z hz

#print axioms raw_true_normal_smooth_without_identification
#print axioms raw_true_input_is_inward
#print axioms raw_literal_input_pair
#print axioms raw_exact_original_inverse
#print axioms raw_actual_velocity_smooth_no_identification
#print axioms raw_actual_time_point_smooth_original_coordinates
#print axioms raw_actual_forward_on_smooth_physical_family
#print axioms raw_actual_inverse_on_smooth_physical_family
#print axioms raw_literal_both_physical_directions
#print axioms raw_native_chart_actual_inverse
#print axioms raw_native_chart_overlap_smooth
#print axioms raw_native_chart_overlap_exact_derivative
#print axioms raw_literal_native_forward_smooth
#print axioms raw_literal_native_inverse_smooth
end CannasChiSmoothReturnRaw
