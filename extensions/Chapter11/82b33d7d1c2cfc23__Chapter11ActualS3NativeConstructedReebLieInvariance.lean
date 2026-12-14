import CannasHarness.Chapter11ActualS3NativeReebLocalPullbackLie
import CannasHarness.Chapter11ActualS3NativeContactReebSmooth

/-! Specialization to the exact constructed smooth native Reeb, with
no separately supplied Reeb or motion required for the chartwise
invariance. A genuine chart-local first-order deformation realizes
both derivatives. It is not asserted to be an integral flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction
open Filter Set Function
open scoped Manifold ContDiff Topology
local notation "I₃" => 𝓘(ℝ, X)
local instance ch11NativeConstructedReebLie_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11NativeConstructedReebLie_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeFirstOrderChartMotion
    (V : ActualS3NativeTangentField) (s : ℝ) (hs : s^2 = 1) (z : ℝ × S3) : S3 :=
  let a := actualStereo s hs
  a.symm (a z.2 + z.1 • actualS3NativeVectorInTrueStereo V s hs (a z.2))

theorem actual_s3_native_first_order_motion_chart_is_literal
    (V : ActualS3NativeTangentField) (s : ℝ) (hs : s^2 = 1) :
    actualS3NativeLocalChartMotion (actualS3NativeFirstOrderChartMotion V s hs) s hs =
      fun z => z.2 + z.1 • actualS3NativeVectorInTrueStereo V s hs z.2 := by
  funext z
  let a := actualStereo s hs
  let v := actualS3NativeVectorInTrueStereo V s hs
  have hT (y : X) : y ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  change a (a.symm (a (a.symm z.2) + z.1 • v (a (a.symm z.2)))) = z.2 + z.1 • v z.2
  rw [a.right_inv (hT z.2),a.right_inv (hT _)]

theorem actual_s3_native_first_order_motion_has_true_initial_native_velocity
    (V : ActualS3NativeTangentField) (hVs : ActualS3NativeVectorSmoothInTrueCharts V)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    ActualS3LocalMotionWithInitialNativeVelocity V (actualS3NativeFirstOrderChartMotion V s hs) s hs p := by
  let a := actualStereo s hs
  let v := actualS3NativeVectorInTrueStereo V s hs
  let Φ := actualS3NativeFirstOrderChartMotion V s hs
  have hT (y : X) : y ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hLit := actual_s3_native_first_order_motion_chart_is_literal V s hs
  constructor
  · rw [hLit]
    have hS : ContDiff ℝ ∞ (Prod.snd : TimeSpace3 → X) := contDiff_snd
    have hF : ContDiff ℝ ∞ (Prod.fst : TimeSpace3 → ℝ) := contDiff_fst
    have hC : ContDiff ℝ ∞ (fun z : TimeSpace3 => z.2 + z.1 • v z.2) :=
      hS.add (hF.smul ((hVs s hs).comp hS))
    exact (contDiff_infty.1 hC 2).contDiffAt
  · exact Filter.Eventually.of_forall fun y => by
      change a.symm (a (a.symm y) + (0 : ℝ) • v (a (a.symm y))) = a.symm y
      rw [zero_smul,add_zero,a.right_inv (hT y)]
  · refine Filter.Eventually.of_forall fun t => ⟨a.symm.map_source (hT _),?_⟩
    let P : X → X := fun y => y + t • v y
    have hvs : ContDiff ℝ ∞ v := hVs s hs
    have hPs : ContDiff ℝ ∞ P := by
      change ContDiff ℝ ∞ (fun y : X => id y + t • v y)
      exact contDiff_id.add (ContDiff.const_smul t hvs)
    have hP : MDifferentiableAt I₃ I₃ P (a p) := ((hPs.differentiable (by simp)) _).mdifferentiableAt
    have hA : MDifferentiableAt I₃ I₃ (a : S3 → X) p :=
      (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt hp
    have hI : MDifferentiableAt I₃ I₃ (a.symm : X → S3) (P (a p)) :=
      (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt_symm (hT (P (a p)))
    exact hI.comp p (hP.comp p hA)
  · exact Filter.Eventually.of_forall fun y => by
      rw [hLit]
      change HasDerivAt (fun t : ℝ => y + t • v y) (v y) 0
      simpa only [id_eq,one_smul] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (v y)).const_add y)

theorem actual_s3_native_constructed_reeb_both_lie_jets_zero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    let R := actualS3NativeReebFromContactVolume α B hμ
    let r := actualS3NativeVectorInTrueStereo R s hs
    actualCoordinateCovectorLieJet3 (actualS3NativeCovectorPullback α s hs) r x = 0 ∧
      actualWeightedDivergence3 (actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo α B) s hs)
        r x = 0 := by
  let R := actualS3NativeReebFromContactVolume α B hμ
  have hR := actual_s3_native_reeb_from_contact_volume_has_original_equations α B hμ
  have hRs := actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo α B hα hB hμ
  have hIns := actual_s3_native_reeb_from_contact_volume_inserts_to_same_exterior α B hμ
  exact ⟨actual_s3_native_reeb_covector_lie_jet_zero α B hα hB R hR hRs s hs x,
    actual_s3_native_reeb_contact_volume_signed_divergence_zero α B hα hB R hRs hIns s hs x⟩

theorem actual_s3_native_constructed_reeb_has_stationary_native_pullbacks_in_every_true_germ
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (h : ActualS3LocalMotionWithInitialNativeVelocity (actualS3NativeReebFromContactVolume α B hμ) Φ s hs p) :
    HasDerivAt (actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp) 0 0 ∧
      HasDerivAt (actualS3NativeVolumePullbackObservedAt (actualS3NativeWedgeOneTwo α B) Φ s hs p hp) 0 0 :=
  actual_s3_native_reeb_true_local_germ_both_pullbacks_stationary α B hα hB
    (actualS3NativeReebFromContactVolume α B hμ)
    (actual_s3_native_reeb_from_contact_volume_has_original_equations α B hμ)
    (actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo α B hα hB hμ)
    (actual_s3_native_reeb_from_contact_volume_inserts_to_same_exterior α B hμ)
    Φ s hs p hp h

theorem actual_s3_native_constructed_reeb_first_order_chart_motion_realizes_zero_variations
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    let Φ := actualS3NativeFirstOrderChartMotion (actualS3NativeReebFromContactVolume α B hμ) s hs
    HasDerivAt (actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp) 0 0 ∧
      HasDerivAt (actualS3NativeVolumePullbackObservedAt (actualS3NativeWedgeOneTwo α B) Φ s hs p hp) 0 0 := by
  let R := actualS3NativeReebFromContactVolume α B hμ
  have hRs := actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo α B hα hB hμ
  let Φ := actualS3NativeFirstOrderChartMotion R s hs
  exact actual_s3_native_constructed_reeb_has_stationary_native_pullbacks_in_every_true_germ
    α B hα hB hμ Φ s hs p hp
    (actual_s3_native_first_order_motion_has_true_initial_native_velocity R hRs s hs p hp)

#print axioms actual_s3_native_first_order_motion_chart_is_literal
#print axioms actual_s3_native_first_order_motion_has_true_initial_native_velocity
#print axioms actual_s3_native_constructed_reeb_both_lie_jets_zero
#print axioms actual_s3_native_constructed_reeb_has_stationary_native_pullbacks_in_every_true_germ
#print axioms actual_s3_native_constructed_reeb_first_order_chart_motion_realizes_zero_variations

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
