import CannasHarness.Chapter11ActualPolynomialOvertwistedDisk

/-! Literal audit for the polynomial example of Cannas p.66 note 10.
The differential and regular tangent line on the true disk are explicit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
open scoped ContDiff
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate Ch11ActualPolynomialOvertwist
open Set Topology

theorem auditActualTwistSignedContactVolume (p : X) :
    actualWedgeOneTwo3 (actualTwistContactCovector p)
      (actualCoordinateExterior actualTwistContactCovector p) coordinateBasis3 =
      1 + (2 * (p 0 ^ 2 + p 1 ^ 2) - 1)^2 :=
  actual_twist_contact_top_coefficient p

theorem auditActualEmbeddedDiskOneSingularClosedCharacteristicLeaf :
    IsEmbedding (fun u : actualTwistClosedDisk => actualTwistDiskGraph u) ∧
    (∃! u : ActualSurfaceCoord,
      u ∈ interior actualTwistClosedDisk ∧
        (actualTwistContactCovector (actualTwistDiskGraph u)).comp (fderiv ℝ actualTwistDiskGraph u) = 0) ∧
    0 < Real.pi ∧
    Function.Periodic (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) Real.pi ∧
    Set.range (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) =
      actualTwistDiskGraph '' frontier actualTwistClosedDisk ∧
    ∀ t : ℝ,
      let u := actualTwistBoundaryCurve t
      let v := fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u)
      HasDerivAt (fun q => actualTwistDiskGraph (actualTwistBoundaryCurve q)) v t ∧
      v ≠ 0 ∧
      Submodule.span ℝ {v} = (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range ⊓
        (actualTwistContactCovector (actualTwistDiskGraph u)).toLinearMap.ker := by
  obtain ⟨_,_,hE,_,_,hPer,hImage,hLine⟩ := actual_twist_graph_disk_has_literal_overtwisted_witness
  refine ⟨hE,?_,Real.pi_pos,hPer,hImage,hLine⟩
  refine ⟨0,⟨actual_twist_origin_is_inside_disk,?_⟩,?_⟩
  · exact (actual_surface_characteristic_vector_eq_zero_iff (actualTwistDiskCovector 0)).1
      ((actual_twist_disk_characteristic_zero_only_origin 0).2 rfl)
  · intro u hu
    exact (actual_twist_disk_characteristic_zero_only_origin u).1
      ((actual_surface_characteristic_vector_eq_zero_iff (actualTwistDiskCovector u)).2 hu.2)

#print axioms auditActualTwistSignedContactVolume
#print axioms auditActualEmbeddedDiskOneSingularClosedCharacteristicLeaf
