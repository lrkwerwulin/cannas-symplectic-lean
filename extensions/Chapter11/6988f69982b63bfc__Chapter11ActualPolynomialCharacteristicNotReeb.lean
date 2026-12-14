import CannasHarness.Chapter11ActualPolynomialAmbientReebField
import CannasHarness.Chapter11ActualPolynomialClosedCharacteristicLeaf

/-! The actual characteristic boundary leaf lies in the fixed height
plane and in the contact plane. The true normalized ambient Reeb vector
has the same angular projection and a negative vertical component. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Ch11OriginalPositiveCoordinate
open Set Filter
open scoped Topology

def actualTwistAngularVector (p : X) : X := ![-p 1,p 0,0]
def actualTwistVerticalVector : X := ![0,0,1]

theorem actual_twist_ambient_reeb_is_angular_plus_vertical (p : X) :
    actualTwistAmbientReeb p =
      (2 / twistAmbientReebDenominator p) • actualTwistAngularVector p +
      ((1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p) • actualTwistVerticalVector := by
  funext i
  fin_cases i
  · change -2 * p 1 / twistAmbientReebDenominator p =
      2 / twistAmbientReebDenominator p * (-p 1) +
      ((1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p) * 0
    ring
  · change 2 * p 0 / twistAmbientReebDenominator p =
      2 / twistAmbientReebDenominator p * p 0 +
      ((1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p) * 0
    ring
  · change (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p =
      2 / twistAmbientReebDenominator p * 0 +
      ((1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p) * 1
    ring

theorem actual_twist_ambient_radius_on_actual_disk_graph (u : ActualSurfaceCoord) :
    twistAmbientRadiusSq (actualTwistDiskGraph u) = twistDiskRadiusSq u := rfl

theorem actual_twist_reeb_on_characteristic_boundary_literal
    (u : ActualSurfaceCoord) (hu : u ∈ actualTwistBoundary) :
    actualTwistAmbientReeb (actualTwistDiskGraph u) = ![-2 * u 1,2 * u 0,-1] := by
  have hs : twistAmbientRadiusSq (actualTwistDiskGraph u) = 1 :=
    (actual_twist_ambient_radius_on_actual_disk_graph u).trans hu
  have hd : twistAmbientReebDenominator (actualTwistDiskGraph u) = 1 := by
    norm_num [twistAmbientReebDenominator,hs]
  unfold actualTwistAmbientReeb
  rw [hd,hs]
  funext i
  fin_cases i
  · change (-2 * u 1) / 1 = _
    norm_num
  · change (2 * u 0) / 1 = _
    norm_num
  · change (1 - 2 * 1 : ℝ) / 1 = -1
    norm_num

theorem actual_twist_boundary_characteristic_true_ambient_jet
    (u : ActualSurfaceCoord) (hu : u ∈ actualTwistBoundary) :
    fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u) =
      ![-2 * u 1,2 * u 0,0] := by
  rw [actual_twist_disk_graph_literal_derivative,
    actual_twist_boundary_characteristic_is_real_rotation u hu]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change 2 * (u 0 * (-2 * u 1) + u 1 * (2 * u 0)) = 0
    ring

theorem actual_twist_boundary_characteristic_jet_is_reeb_plus_vertical
    (u : ActualSurfaceCoord) (hu : u ∈ actualTwistBoundary) :
    fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u) =
      actualTwistAmbientReeb (actualTwistDiskGraph u) + actualTwistVerticalVector := by
  rw [actual_twist_boundary_characteristic_true_ambient_jet u hu,
    actual_twist_reeb_on_characteristic_boundary_literal u hu]
  funext i
  fin_cases i
  · change -2 * u 1 = -2 * u 1 + 0
    ring
  · change 2 * u 0 = 2 * u 0 + 0
    ring
  · change (0 : ℝ) = -1 + 1
    norm_num

theorem actual_twist_ambient_graph_tangent_iff (u : ActualSurfaceCoord) (v : X) :
    v ∈ (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range ↔
      v 2 = 2 * (u 0 * v 0 + u 1 * v 1) := by
  constructor
  · rintro ⟨w,rfl⟩
    change (fderiv ℝ actualTwistDiskGraph u w) 2 =
      2 * (u 0 * fderiv ℝ actualTwistDiskGraph u w 0 +
        u 1 * fderiv ℝ actualTwistDiskGraph u w 1)
    rw [actual_twist_disk_graph_literal_derivative]
    rfl
  · intro h
    refine ⟨![v 0,v 1],?_⟩
    change fderiv ℝ actualTwistDiskGraph u ![v 0,v 1] = v
    rw [actual_twist_disk_graph_literal_derivative]
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h.symm

theorem actual_twist_boundary_ambient_reeb_is_transverse_to_actual_disk
    (u : ActualSurfaceCoord) (hu : u ∈ actualTwistBoundary) :
    actualTwistAmbientReeb (actualTwistDiskGraph u) ∉
      (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range := by
  rw [actual_twist_ambient_graph_tangent_iff,actual_twist_reeb_on_characteristic_boundary_literal u hu]
  change ¬((-1 : ℝ) = 2 * (u 0 * (-2 * u 1) + u 1 * (2 * u 0)))
  intro h
  linarith only [h,show 2 * (u 0 * (-2 * u 1) + u 1 * (2 * u 0)) = 0 by ring]

theorem actual_twist_boundary_has_no_nonzero_reparametrized_reeb_jet
    (f : ℝ → X) (t k : ℝ)
    (hIn : ∀ᶠ y in 𝓝 t, f y ∈ actualTwistDiskGraph '' actualTwistBoundary)
    (hD : HasDerivAt f (k • actualTwistAmbientReeb (f t)) t) : k = 0 := by
  have h1 : (fun y => f y 2) =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [hIn] with y hy
    rcases hy with ⟨u,hu,he⟩
    rw [← he]
    exact hu
  have hzero := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h1
  have hZ := (coord 2).hasFDerivAt.comp_hasDerivAt t hD
  change HasDerivAt (fun y => f y 2) (k * actualTwistAmbientReeb (f t) 2) t at hZ
  have heq := hZ.deriv.symm.trans hzero.deriv
  rcases hIn.self_of_nhds with ⟨u,hu,he⟩
  rw [← he,actual_twist_reeb_on_characteristic_boundary_literal u hu] at heq
  change k * (-1) = 0 at heq
  linarith only [heq]

theorem actual_twist_characteristic_closed_leaf_is_not_ambient_reeb_trajectory
    (t : ℝ) :
    ¬HasDerivAt (actualTwistDiskGraph ∘ actualTwistBoundaryCurve)
      (actualTwistAmbientReeb ((actualTwistDiskGraph ∘ actualTwistBoundaryCurve) t)) t := by
  intro h
  have hNo := actual_twist_boundary_has_no_nonzero_reparametrized_reeb_jet
    (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) t 1
    (Filter.Eventually.of_forall fun y => ⟨actualTwistBoundaryCurve y,
      actual_twist_boundary_curve_lies_on_circle y,rfl⟩) (by simpa only [one_smul] using h)
  exact one_ne_zero hNo

#print axioms actual_twist_ambient_reeb_is_angular_plus_vertical
#print axioms actual_twist_ambient_radius_on_actual_disk_graph
#print axioms actual_twist_reeb_on_characteristic_boundary_literal
#print axioms actual_twist_boundary_characteristic_true_ambient_jet
#print axioms actual_twist_boundary_characteristic_jet_is_reeb_plus_vertical
#print axioms actual_twist_ambient_graph_tangent_iff
#print axioms actual_twist_boundary_ambient_reeb_is_transverse_to_actual_disk
#print axioms actual_twist_boundary_has_no_nonzero_reparametrized_reeb_jet
#print axioms actual_twist_characteristic_closed_leaf_is_not_ambient_reeb_trajectory

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
