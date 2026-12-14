import CannasHarness.Chapter11ActualPolynomialAmbientReebConservation

/-! Signed statement checks on the actual model and graphs rather
than on an assumed Reeb vector or on an unrelated standard contact sphere. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
open Set Filter
open scoped Topology ContDiff
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Ch11ActualPolynomialOvertwist

theorem auditActualPolynomialNativeNormalizedReeb (p v : X) :
    (actualTwistContactCovector p v = 1 ∧
      ∀ w : X, actualCoordinateExterior actualTwistContactCovector p ![v,w] = 0) ↔
    v = ![-2 * p 1 / (1 - 2 * twistAmbientRadiusSq p + 2 * twistAmbientRadiusSq p ^ 2),
          2 * p 0 / (1 - 2 * twistAmbientRadiusSq p + 2 * twistAmbientRadiusSq p ^ 2),
          (1 - 2 * twistAmbientRadiusSq p) / (1 - 2 * twistAmbientRadiusSq p + 2 * twistAmbientRadiusSq p ^ 2)] :=
  actual_twist_ambient_reeb_iff_equations p v

theorem auditActualPolynomialBoundaryJetAndTransversality (u : ActualSurfaceCoord)
    (hu : u ∈ actualTwistBoundary) :
    actualTwistAmbientReeb (actualTwistDiskGraph u) = ![-2 * u 1,2 * u 0,-1] ∧
    fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u) = ![-2 * u 1,2 * u 0,0] ∧
    actualTwistAmbientReeb (actualTwistDiskGraph u) ∉
      (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range :=
  ⟨actual_twist_reeb_on_characteristic_boundary_literal u hu,
    actual_twist_boundary_characteristic_true_ambient_jet u hu,
    actual_twist_boundary_ambient_reeb_is_transverse_to_actual_disk u hu⟩

theorem auditActualBoundaryAllNonzeroReparametrizedReebGermsExcluded
    (f : ℝ → X) (t k : ℝ) (hk : k ≠ 0)
    (hf : ∀ᶠ y in 𝓝 t, f y ∈ actualTwistDiskGraph '' actualTwistBoundary) :
    ¬HasDerivAt f (k • actualTwistAmbientReeb (f t)) t :=
  fun h => hk (actual_twist_boundary_has_no_nonzero_reparametrized_reeb_jet f t k hf h)

theorem auditActualAmbientReebCircleIsSeparateRegularClosedOrbit (z t : ℝ) :
    Function.Periodic (actualTwistClosedReebCircle z) (Real.pi / 2) ∧
    HasDerivAt (actualTwistClosedReebCircle z)
      (actualTwistAmbientReeb (actualTwistClosedReebCircle z t)) t ∧
    actualTwistAmbientReeb (actualTwistClosedReebCircle z t) ≠ 0 ∧
    actualTwistClosedReebCircle z t ∉ actualTwistDiskGraph '' actualTwistBoundary :=
  ⟨actual_twist_reeb_circle_angular_period z,
    actual_twist_reeb_circle_solves_original_ambient_equation z t,
    actual_twist_ambient_reeb_ne_zero _,
    actual_twist_reeb_circle_is_disjoint_from_disk_characteristic_boundary z t⟩

theorem auditActualAmbientReebCirclePeriodLattice (z T : ℝ) :
    Function.Periodic (actualTwistClosedReebCircle z) T ↔
      ∃ n : ℤ, T = (n : ℝ) * (Real.pi / 2) :=
  actual_twist_reeb_circle_periods_are_exact_integer_clock z T

theorem auditActualAmbientReebPeriodicRadiusObstruction (f : ℝ → X) (T t : ℝ)
    (hf : ∀ y : ℝ, HasDerivAt f (actualTwistAmbientReeb (f y)) y)
    (hn : T ≠ 0) (hp : Function.Periodic f T) : twistAmbientRadiusSq (f t) = 1 / 2 :=
  actual_twist_ambient_reeb_periodic_curve_requires_half_radius_sq f hf hn hp t

#print axioms auditActualPolynomialNativeNormalizedReeb
#print axioms auditActualPolynomialBoundaryJetAndTransversality
#print axioms auditActualBoundaryAllNonzeroReparametrizedReebGermsExcluded
#print axioms auditActualAmbientReebCircleIsSeparateRegularClosedOrbit
#print axioms auditActualAmbientReebCirclePeriodLattice
#print axioms auditActualAmbientReebPeriodicRadiusObstruction
