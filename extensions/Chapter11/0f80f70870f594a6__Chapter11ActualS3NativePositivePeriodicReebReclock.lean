import CannasHarness.Chapter11ActualPeriodicPositiveReebClock
import CannasHarness.Chapter11ActualS3NativeNormalizedContactField
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The printed positive normalization on the literal native S³
tangent field transports each given real periodic trajectory by
a globally defined increasing clock. This does not supply a
flow or a periodic trajectory for either field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Function TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent

open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open CannasHarness.Ch11ActualPositiveReebClock

local notation "I1" => 𝓘(ℝ,ℝ)
local notation "I3" => 𝓘(ℝ,X)
@[reducible] local instance instActualS3NativePositiveReclockChartedSpace :
    ChartedSpace X S3 := actualS3TwoChartedSpace
local instance instActualS3NativePositiveReclockManifold : IsManifold I3 ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

/-- The speed in the actual book normalization; no auxiliary measure. -/
def actualS3NativeReebNormalizationSpeed (α : NativeCotangentField)
    (V : ActualS3NativeTangentField) (p : S3) : ℝ := α p (V p)

theorem actual_s3_native_reeb_normalization_speed_smooth
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V) :
    ContMDiff I3 I1 ∞ (actualS3NativeReebNormalizationSpeed α V) := by
  intro p
  have hAt (s : ℝ) (hs : s^2 = 1) (hp : p ∈ (actualStereo s hs).source) :
      ContMDiffAt I3 I1 ∞ (actualS3NativeReebNormalizationSpeed α V) p := by
    let a := actualStereo s hs
    let C : X → ℝ := fun x => actualS3NativeCovectorPullback α s hs x
      (actualS3NativeVectorInTrueStereo V s hs x)
    have hAtl : a ∈ atlas X S3 := ⟨s,hs,rfl⟩
    have ha : ContMDiffAt I3 I3 ∞ (a : S3 → X) p :=
      contMDiffAt_of_mem_maximalAtlas (I := I3) (IsManifold.subset_maximalAtlas (I := I3) (n := ∞) hAtl) hp
    have hC : ContDiff ℝ ∞ C := (hα s hs).clm_apply (hV s hs)
    have hM : ContMDiffAt I3 I1 ∞ C (a p) := hC.contDiffAt.contMDiffAt
    refine (hM.comp p ha).congr_of_eventuallyEq ?_
    filter_upwards [a.open_source.mem_nhds hp] with q hq
    change actualS3NativeReebNormalizationSpeed α V q = C (a q)
    change α q (V q) = actualS3NativeCovectorPullback α s hs (a q)
      (actualS3NativeVectorInTrueStereo V s hs (a q))
    rw [actual_s3_native_speed_is_true_chart_evaluation]
    change α q (V q) = α (a.symm (a q)) (V (a.symm (a q)))
    rw [a.left_inv hq]
  rcases actual_native_covector_stereo_cover p with hn | hs
  · exact hAt 1 actualNorthSign hn
  · exact hAt (-1) actualSouthSign hs

/-- A true native derivative, including the actual base point of the tangent. -/
def ActualS3NativeTrajectory (V : ActualS3NativeTangentField) (g : ℝ → S3) : Prop :=
  ∀ t, HasMFDerivAt I1 I3 g t (ContinuousLinearMap.toSpanSingleton ℝ (V (g t)))

theorem actual_s3_native_trajectory_continuous
    {V : ActualS3NativeTangentField} {g : ℝ → S3} (hg : ActualS3NativeTrajectory V g) :
    Continuous g :=
  continuous_iff_continuousAt.2 (fun t => (hg t).continuousAt)

theorem actual_s3_native_trajectory_reparametrized_velocity
    {V W : ActualS3NativeTangentField} {g : ℝ → S3} {ψ c : ℝ → ℝ}
    (hg : ActualS3NativeTrajectory V g) (hψ : ∀ s, HasDerivAt ψ (c s) s)
    (hV : ∀ s, c s • V (g (ψ s)) = W (g (ψ s))) :
    ActualS3NativeTrajectory W (g ∘ ψ) := by
  intro s
  have hInner : HasMFDerivAt I1 I1 ψ s (ContinuousLinearMap.toSpanSingleton ℝ (c s)) :=
    (hψ s).hasFDerivAt.hasMFDerivAt
  have hDer := (hg (ψ s)).comp s hInner
  let D : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ (V (g (ψ s)))
  let C : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (c s)
  have hEq : D.comp C = ContinuousLinearMap.toSpanSingleton ℝ (W (g (ψ s))) := by
    have hOne : (D.comp C) 1 = c s • V (g (ψ s)) := by
      simp only [D,C,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
        one_smul]
    calc
      D.comp C = ContinuousLinearMap.toSpanSingleton ℝ ((D.comp C) 1) :=
        (ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) (D.comp C)).symm
      _ = _ := by rw [hOne,hV s]
  change HasMFDerivAt I1 I3 (g ∘ ψ) s (D.comp C) at hDer
  rw [hEq] at hDer
  exact hDer

/-- A literal same-image transfer, with both clocks, old phase zero and
the exact new positive period exposed. -/
theorem actual_s3_native_periodic_trajectory_given_positive_clock
    {V W : ActualS3NativeTangentField} {g : ℝ → S3} {c : ℝ → ℝ} {P : ℝ}
    (hg : ActualS3NativeTrajectory V g) (hperiod : Periodic g P) (hP : 0 < P)
    (hc : Continuous c) (hcPer : Periodic c P) (hpos : ∀ t, 0 < c t)
    (hW : ∀ t, (c t)⁻¹ • V (g t) = W (g t)) :
    ∃ η : ℝ → S3,
      ActualS3NativeTrajectory W η ∧
      Periodic η (actualPositiveTraceClock c P) ∧ 0 < actualPositiveTraceClock c P ∧
      (∀ t, η (actualPositiveTraceClock c t) = g t) ∧
      Set.range η = Set.range g ∧ η 0 = g 0 := by
  let T := actualPositiveTraceClockEquiv c P hc hcPer hpos hP
  let ψ : ℝ → ℝ := fun s => T.symm s
  let η := g ∘ ψ
  have hEval (t : ℝ) : η (actualPositiveTraceClock c t) = g t := by
    change g (T.symm (T t)) = g t
    rw [T.symm_apply_apply]
  refine ⟨η, ?_,?_,actual_positive_trace_clock_strictly_positive_period hc hpos hP,hEval,?_,?_⟩
  · exact actual_s3_native_trajectory_reparametrized_velocity hg
      (actual_positive_trace_clock_inverse_has_derivative c P hc hcPer hpos hP)
      (fun s => hW (ψ s))
  · intro s
    change g (T.symm (s + actualPositiveTraceClock c P)) = g (T.symm s)
    rw [actual_positive_trace_clock_inverse_sends_new_period_to_original c P hc hcPer hpos hP]
    exact hperiod (T.symm s)
  · apply le_antisymm
    · rintro p ⟨s,rfl⟩
      exact ⟨ψ s,rfl⟩
    · rintro p ⟨t,rfl⟩
      exact ⟨actualPositiveTraceClock c t,hEval t⟩
  · simpa only [actual_positive_trace_clock_zero] using hEval 0

theorem actual_s3_native_positive_trajectory_turns_into_normalized_reeb
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hpos : ∀ p, 0 < α p (V p))
    {g : ℝ → S3} {P : ℝ}
    (hg : ActualS3NativeTrajectory V g) (hperiod : Periodic g P) (hP : 0 < P) :
    let c : ℝ → ℝ := fun t => α (g t) (V (g t))
    ∃ η : ℝ → S3,
      ActualS3NativeTrajectory (actualS3NativeNormalizedPositiveField α V) η ∧
      Periodic η (actualPositiveTraceClock c P) ∧ 0 < actualPositiveTraceClock c P ∧
      (∀ t, η (actualPositiveTraceClock c t) = g t) ∧
      Set.range η = Set.range g ∧ η 0 = g 0 := by
  let a := actualS3NativeReebNormalizationSpeed α V
  have ha : Continuous a := (actual_s3_native_reeb_normalization_speed_smooth α V hα hV).continuous
  exact actual_s3_native_periodic_trajectory_given_positive_clock hg hperiod hP
    (ha.comp (actual_s3_native_trajectory_continuous hg)) (fun t => congrArg a (hperiod t))
    (fun t => hpos (g t)) (fun _ => rfl)

theorem actual_s3_native_normalized_reeb_turns_back_into_positive_trajectory
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hpos : ∀ p, 0 < α p (V p))
    {g : ℝ → S3} {P : ℝ}
    (hg : ActualS3NativeTrajectory (actualS3NativeNormalizedPositiveField α V) g)
    (hperiod : Periodic g P) (hP : 0 < P) :
    let c : ℝ → ℝ := fun t => (α (g t) (V (g t)))⁻¹
    ∃ η : ℝ → S3,
      ActualS3NativeTrajectory V η ∧
      Periodic η (actualPositiveTraceClock c P) ∧ 0 < actualPositiveTraceClock c P ∧
      (∀ t, η (actualPositiveTraceClock c t) = g t) ∧
      Set.range η = Set.range g ∧ η 0 = g 0 := by
  let a := actualS3NativeReebNormalizationSpeed α V
  let b : S3 → ℝ := fun p => (a p)⁻¹
  have ha : Continuous a := (actual_s3_native_reeb_normalization_speed_smooth α V hα hV).continuous
  have hb : Continuous b := ha.inv₀ (fun p => ne_of_gt (hpos p))
  refine actual_s3_native_periodic_trajectory_given_positive_clock hg hperiod hP
    (hb.comp (actual_s3_native_trajectory_continuous hg)) (fun t => congrArg b (hperiod t))
    (fun t => inv_pos.mpr (hpos (g t))) ?_
  intro t
  change ((a (g t))⁻¹)⁻¹ • ((a (g t))⁻¹ • V (g t)) = V (g t)
  have hne : a (g t) ≠ 0 := ne_of_gt (hpos (g t))
  rw [inv_inv,smul_smul,mul_inv_cancel₀ hne,one_smul]

def ActualS3NativeNonconstantPeriodicTrajectoryExists (V : ActualS3NativeTangentField) : Prop :=
  ∃ (g : ℝ → S3) (P : ℝ), ActualS3NativeTrajectory V g ∧ Periodic g P ∧ 0 < P ∧
    ∃ s t : ℝ, g s ≠ g t

theorem actual_s3_native_positive_normalization_preserves_periodic_trajectory_existence
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hpos : ∀ p, 0 < α p (V p)) :
    ActualS3NativeNonconstantPeriodicTrajectoryExists V ↔
      ActualS3NativeNonconstantPeriodicTrajectoryExists (actualS3NativeNormalizedPositiveField α V) := by
  constructor
  · rintro ⟨g,P,hg,hper,hP,s,t,hst⟩
    obtain ⟨η,hη,hηP,hPos,hvalues,-,-⟩ :=
      actual_s3_native_positive_trajectory_turns_into_normalized_reeb α V hα hV hpos hg hper hP
    have hn : η (actualPositiveTraceClock (fun u => α (g u) (V (g u))) s) ≠
        η (actualPositiveTraceClock (fun u => α (g u) (V (g u))) t) :=
      fun h => hst ((hvalues s).symm.trans (h.trans (hvalues t)))
    exact ⟨η,_,hη,hηP,hPos,_,_,hn⟩
  · rintro ⟨g,P,hg,hper,hP,s,t,hst⟩
    obtain ⟨η,hη,hηP,hPos,hvalues,-,-⟩ :=
      actual_s3_native_normalized_reeb_turns_back_into_positive_trajectory α V hα hV hpos hg hper hP
    have hn : η (actualPositiveTraceClock (fun u => (α (g u) (V (g u)))⁻¹) s) ≠
        η (actualPositiveTraceClock (fun u => (α (g u) (V (g u)))⁻¹) t) :=
      fun h => hst ((hvalues s).symm.trans (h.trans (hvalues t)))
    exact ⟨η,_,hη,hηP,hPos,_,_,hn⟩

#print axioms actual_s3_native_reeb_normalization_speed_smooth
#print axioms actual_s3_native_trajectory_continuous
#print axioms actual_s3_native_trajectory_reparametrized_velocity
#print axioms actual_s3_native_periodic_trajectory_given_positive_clock
#print axioms actual_s3_native_positive_trajectory_turns_into_normalized_reeb
#print axioms actual_s3_native_normalized_reeb_turns_back_into_positive_trajectory
#print axioms actual_s3_native_positive_normalization_preserves_periodic_trajectory_existence
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
