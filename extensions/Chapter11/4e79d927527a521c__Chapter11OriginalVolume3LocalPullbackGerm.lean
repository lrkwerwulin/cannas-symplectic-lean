import CannasHarness.Chapter11OriginalVolume3ActualLieContraction

/-! The genuine real b010 pullback derivative requires only a two-sided
space-time C² germ at the point and a time-zero identity germ in space.
The already verified determinant jet theorem is reused on an auxiliary
total family with identity time-zero slice; its actual pullback curve and
all required jets agree with the given one at this point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction
open Filter Set Function
open scoped ContDiff Topology

theorem actual_volume3_c2_germ_eventually_differentiable
    {Γ : TimeSpace3 → X3} {p : X3} (hΓ : ContDiffAt ℝ 2 Γ (0,p)) :
    ∀ᶠ q in 𝓝 ((0,p) : TimeSpace3), DifferentiableAt ℝ Γ q := by
  obtain ⟨U,hU,hC⟩ := hΓ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hU with ⟨O,hOU,hO,hp⟩
  filter_upwards [hO.mem_nhds hp] with q hq
  exact ((hC.mono hOU q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)

theorem actual_volume3_zero_time_velocity_of_differentiableAt
    {Γ : TimeSpace3 → X3} {p : X3} (hΓ : DifferentiableAt ℝ Γ (0,p)) :
    HasDerivAt (fun t => actualVolumeSlice3 Γ t p) (actualZeroTimeGenerator3 Γ p) 0 :=
  hΓ.hasFDerivAt.comp_hasDerivAt 0 (actual_temporal_line_derivative3 p 0)

theorem actual_volume3_germ_zero_time_generator_spatial_derivative
    {Γ : TimeSpace3 → X3} {p : X3} (hΓ : ContDiffAt ℝ 2 Γ (0,p)) :
    HasFDerivAt (actualZeroTimeGenerator3 Γ) (actualGeneratorSpatialDerivative3 Γ p) p := by
  let L := ContinuousLinearMap.apply ℝ X3 (show TimeSpace3 from (1,0))
  have hD : HasFDerivAt (fderiv ℝ Γ) (fderiv ℝ (fderiv ℝ Γ) (0,p)) (0,p) :=
    ((hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact L.hasFDerivAt.comp p (hD.comp p (actual_spatial_line_derivative3 0 p))

theorem actual_volume3_germ_zero_time_jacobian_derivative
    {Γ : TimeSpace3 → X3} {p : X3} (hΓ : ContDiffAt ℝ 2 Γ (0,p)) (i j : Fin 3) :
    HasDerivAt (fun t => actualJacobianRows3 (actualVolumeSlice3 Γ t) p i j)
      (actualGeneratorSpatialDerivative3 Γ p (coordinateBasis3 i) j) 0 := by
  let E := ContinuousLinearMap.apply ℝ X3 (actualSpaceEntry3 (coordinateBasis3 i))
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  let L := fderiv ℝ (fderiv ℝ Γ) (0,p)
  have hD : HasFDerivAt (fderiv ℝ Γ) L (0,p) :=
    ((hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hP := P.hasFDerivAt.comp_hasDerivAt 0
    (E.hasFDerivAt.comp_hasDerivAt 0 (hD.comp_hasDerivAt 0 (actual_temporal_line_derivative3 p 0)))
  have ht : ContinuousAt (fun t : ℝ => (t,p)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ Γ (t,p) :=
    ht.eventually (actual_volume3_c2_germ_eventually_differentiable hΓ)
  have hEq : (fun t => actualJacobianRows3 (actualVolumeSlice3 Γ t) p i j) =ᶠ[𝓝 0]
      fun t => fderiv ℝ Γ (t,p) (actualSpaceEntry3 (coordinateBasis3 i)) j := by
    filter_upwards [hloc] with t hAt
    have hJ : fderiv ℝ (actualVolumeSlice3 Γ t) p =
        (fderiv ℝ Γ (t,p)).comp actualSpaceEntry3 :=
      (hAt.hasFDerivAt.comp p (actual_spatial_line_derivative3 t p)).fderiv
    change fderiv ℝ (actualVolumeSlice3 Γ t) p (coordinateBasis3 i) j = _
    rw [hJ]
    rfl
  have hS : IsSymmSndFDerivAt ℝ Γ (0,p) := hΓ.isSymmSndFDerivAt (by simp)
  change HasDerivAt _ (L (actualSpaceEntry3 (coordinateBasis3 i)) (1,0) j) 0
  rw [hS.eq (actualSpaceEntry3 (coordinateBasis3 i)) (1,0)]
  exact hP.congr_of_eventuallyEq hEq

theorem actual_volume3_pullback_derivative_from_true_local_germ
    (g : X3 → ℝ) (Γ : TimeSpace3 → X3) (v : X3 → X3) (p : X3)
    (hg : DifferentiableAt ℝ g p) (hΓ : ContDiffAt ℝ 2 Γ (0,p))
    (h0 : actualVolumeSlice3 Γ 0 =ᶠ[𝓝 p] id)
    (hv : actualZeroTimeGenerator3 Γ =ᶠ[𝓝 p] v) :
    HasDerivAt (fun t => actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p)
      (actualContractedVolume3Exterior g v p) 0 := by
  let φ := actualVolumeSlice3 Γ
  let ψ : ℝ → X3 → X3 := fun t => if t = 0 then id else φ t
  have hp0 : φ 0 p = p := h0.self_of_nhds
  have hψ0 : ψ 0 = id := by simp [ψ]
  have hvalue (t : ℝ) : ψ t p = φ t p := by
    by_cases ht : t = 0
    · subst t
      rw [hψ0]
      exact hp0.symm
    · simp [ψ,ht]
  have hspatial (t : ℝ) : fderiv ℝ (ψ t) p = fderiv ℝ (φ t) p := by
    by_cases ht : t = 0
    · subst t
      rw [hψ0]
      exact h0.fderiv_eq.symm
    · simp [ψ,ht]
  have hV : HasFDerivAt v (actualGeneratorSpatialDerivative3 Γ p) p :=
    (actual_volume3_germ_zero_time_generator_spatial_derivative hΓ).congr_of_eventuallyEq hv.symm
  have hP : HasDerivAt (fun t => ψ t p) (v p) 0 := by
    rw [funext hvalue]
    exact (actual_volume3_zero_time_velocity_of_differentiableAt
      (hΓ.differentiableAt (by norm_num))).congr_deriv hv.self_of_nhds
  have hJ (i j : Fin 3) : HasDerivAt (fun t => actualJacobianRows3 (ψ t) p i j)
      (actualGeneratorSpatialDerivative3 Γ p (coordinateBasis3 i) j) 0 := by
    have he : (fun t => actualJacobianRows3 (ψ t) p i j) =
        fun t => actualJacobianRows3 (φ t) p i j := by
      funext t
      simp only [actualJacobianRows3,hspatial]
    rw [he]
    exact actual_volume3_germ_zero_time_jacobian_derivative hΓ i j
  have he : (fun t => actualPullbackVolume3 g ψ t p) =
      fun t => actualPullbackVolume3 g φ t p := by
    funext t
    simp only [actualPullbackVolume3,hvalue,hspatial]
  have h := actual_pullback_volume_derivative_from_exact_jets g ψ v p
    (fderiv ℝ g p) (actualGeneratorSpatialDerivative3 Γ p) hg.hasFDerivAt hV hψ0 hP hJ
  rwa [he] at h

#print axioms actual_volume3_c2_germ_eventually_differentiable
#print axioms actual_volume3_zero_time_velocity_of_differentiableAt
#print axioms actual_volume3_germ_zero_time_generator_spatial_derivative
#print axioms actual_volume3_germ_zero_time_jacobian_derivative
#print axioms actual_volume3_pullback_derivative_from_true_local_germ
end CannasHarness.Smooth.Ch11OriginalVolumeContraction
