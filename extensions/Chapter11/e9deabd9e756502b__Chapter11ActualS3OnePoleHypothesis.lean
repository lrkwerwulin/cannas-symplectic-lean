import CannasHarness.Chapter11ActualS3SmoothNativeCovector

/-! One-pole regularity for the original stereographic charts. Only
the first coordinate two-form is assumed closed and smooth everywhere.
On the punctured second chart the actual inverse derivative forces the
given second form to be the exterior of a locally smooth pullback.
Closure at the omitted origin follows already from C¹ there. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Ch11ActualS3RadialTwo Ch11ActualS3Stereo
open Set Filter Function
open scoped ContDiff Topology

theorem actual_coordinate_exterior_one_is_smooth_at {A : X → Cov} {x : X}
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (actualCoordinateExterior A) x := by
  let L : (X →L[ℝ] AltOne) →L[ℝ] AltTwo :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  let f := covToActualOne ∘ A
  have hf : ContDiffAt ℝ ∞ f x := covToActualOne.contDiff.contDiffAt.comp x hA
  have hL : ContDiffAt ℝ ∞ (fun D : X →L[ℝ] AltOne => L D) (fderiv ℝ f x) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] AltOne) (F := AltTwo) L).contDiffAt
  exact hL.comp x (hf.fderiv_right (by simp))

theorem actual_coordinate_exterior_one_is_closed_at {A : X → Cov} {x : X}
    (hA : ContDiffAt ℝ 2 A x) : actualCoordinateExteriorTwo (actualCoordinateExterior A) x = 0 := by
  let L : (X →L[ℝ] AltOne) →L[ℝ] AltTwo :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  let f := covToActualOne ∘ A
  have hf : ContDiffAt ℝ 2 f x := covToActualOne.contDiff.contDiffAt.comp x hA
  have hS : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : HasFDerivAt (fun D : X →L[ℝ] AltOne => L D) L (fderiv ℝ f x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := X →L[ℝ] AltOne) (F := AltTwo) L
  have hLD : HasFDerivAt (L ∘ fderiv ℝ f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := X →L[ℝ] AltOne) (G := AltTwo)
      (f := fderiv ℝ f) (g := fun D : X →L[ℝ] AltOne => L D) x hL hD.hasFDerivAt
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (L ∘ fderiv ℝ f) x) = 0
  rw [hLD.fderiv]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (fun u v => hS.eq u v)

theorem actual_opposite_two_form_is_literal_reverse_pullback
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) {Ω₁ Ω₂ : X → AltTwo}
    (h : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    {y : X} (hy : y ≠ 0) :
    Ω₂ y = actualCoordinatePullTwo ((actualStereoSwitch s hs ht).symm : X → X) Ω₁ y := by
  let e := actualStereoSwitch s hs ht
  have hyT : y ∈ e.target := by
    change y ∈ ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).target
    rwa [actual_stereo_transition_target s hs ht]
  let x := e.symm y
  have hxE : x ∈ e.source := e.symm.map_source hyT
  have hx : x ≠ 0 := by
    change x ∈ ({0}ᶜ : Set X)
    rw [← actual_stereo_transition_source s hs ht]
    exact hxE
  have hexy : e x = y := e.right_inv hyT
  have hh := actual_two_forms_agree_as_pullback_on_true_puncture s hs ht h hx
  let d := fderiv ℝ (e : X → X) x
  let dr := fderiv ℝ (e.symm : X → X) y
  have hdd : d.comp dr = ContinuousLinearMap.id ℝ X := by
    have hj := actual_stereo_switch_jet_forward_comp s hs ht hx
    change d.comp (fderiv ℝ (e.symm : X → X) (e x)) = _ at hj
    rw [hexy] at hj
    exact hj
  apply ContinuousAlternatingMap.ext
  intro u
  have hv (i : Fin 2) : d (dr (u i)) = u i := congrArg (fun D : X →L[ℝ] X => D (u i)) hdd
  have hEval := congrArg (fun D : AltTwo => D (fun i => dr (u i))) hh
  change Ω₁ x (fun i => dr (u i)) = Ω₂ (e x) (fun i => d (dr (u i))) at hEval
  change Ω₂ y u = Ω₁ x (fun i => dr (u i))
  simpa only [hexy,hv] using hEval.symm

theorem actual_closed_first_two_form_forces_second_smooth_closed_off_origin
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) {Ω₁ Ω₂ : X → AltTwo}
    (h₁ : ContDiff ℝ ∞ Ω₁) (hc₁ : ∀ x, actualCoordinateExteriorTwo Ω₁ x = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    {y : X} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ Ω₂ y ∧ actualCoordinateExteriorTwo Ω₂ y = 0 := by
  let A := actualRadialTwoPrimitive Ω₁ 0
  let e := actualStereoSwitch s hs ht
  let F : X → X := e.symm
  let B := actualCoordinatePullOne F A
  have hA : ContDiff ℝ ∞ A := actual_radial_two_primitive_smooth h₁ 0
  have hdA : actualCoordinateExterior A = Ω₁ :=
    funext (actual_radial_two_primitive_exterior h₁ hc₁ 0)
  have hu : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
  have hF {z : X} (hz : z ≠ 0) : ContDiffAt ℝ ∞ F z := by
    change ContDiffAt ℝ ∞ ((actualStereoSwitch s hs ht).symm : X → X) z
    rw [actual_stereo_switch_reverse_eq s hs ht hu]
    exact actual_stereo_switch_contDiffAt (-s) ht hu hz
  have hB : ContDiffAt ℝ ∞ B y := actual_coordinate_pull_one_smooth
    (hF hy) (hA.contDiffAt (x := F y))
  have hEq : Ω₂ =ᶠ[𝓝 y] actualCoordinateExterior B := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({0}ᶜ : Set X) from hy)] with z hz
    have hF₂ : ContDiffAt ℝ 2 F z := contDiffAt_infty.1 (hF hz) 2
    have hD : DifferentiableAt ℝ A (F z) := hA.differentiable (by simp) (F z)
    have hPull := actual_coordinate_exterior_pull_one hF₂ hD
    change actualCoordinateExterior B z = actualCoordinatePullTwo F (actualCoordinateExterior A) z at hPull
    rw [hdA] at hPull
    exact (actual_opposite_two_form_is_literal_reverse_pullback s hs ht h hz).trans hPull.symm
  refine ⟨(actual_coordinate_exterior_one_is_smooth_at hB).congr_of_eventuallyEq hEq,?_⟩
  unfold actualCoordinateExteriorTwo
  rw [hEq.fderiv_eq]
  exact actual_coordinate_exterior_one_is_closed_at (contDiffAt_infty.1 hB 2)

theorem actual_two_form_exterior_at_origin_from_true_puncture
    {Ω : X → AltTwo} (h₀ : ContDiffAt ℝ 1 Ω 0)
    (hh : ∀ y : X, y ≠ 0 → actualCoordinateExteriorTwo Ω y = 0) :
    actualCoordinateExteriorTwo Ω 0 = 0 := by
  let L : (X →L[ℝ] AltTwo) →L[ℝ] AltThree :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  have hC : ContinuousAt (actualCoordinateExteriorTwo Ω) (0 : X) :=
    L.continuous.continuousAt.comp (h₀.continuousAt_fderiv one_ne_zero)
  have hlim : Tendsto (actualCoordinateExteriorTwo Ω) (𝓝[≠] (0 : X))
      (𝓝 (actualCoordinateExteriorTwo Ω 0)) := hC.continuousWithinAt
  have hp : ∀ᶠ y : X in 𝓝[≠] (0 : X), y ≠ 0 :=
    eventually_nhdsWithin_iff.2 (Eventually.of_forall (fun _ hy => hy))
  have hEq : actualCoordinateExteriorTwo Ω =ᶠ[𝓝[≠] (0 : X)] (fun _ => 0) := hp.mono hh
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hEq

theorem actual_closed_two_chart_data_from_only_second_origin_smoothness
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) {Ω₁ Ω₂ : X → AltTwo}
    (h₁ : ContDiff ℝ ∞ Ω₁) (hc₁ : ∀ x, actualCoordinateExteriorTwo Ω₁ x = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    (h₀ : ContDiffAt ℝ ∞ Ω₂ 0) : ActualSmoothClosedTwoChartData s hs ht Ω₁ Ω₂ := by
  have hn {y : X} (hy : y ≠ 0) := actual_closed_first_two_form_forces_second_smooth_closed_off_origin
    s hs ht h₁ hc₁ h hy
  refine ⟨h₁,contDiff_iff_contDiffAt.mpr ?_,hc₁,?_,h⟩
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact h₀
    · exact (hn hy).1
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact actual_two_form_exterior_at_origin_from_true_puncture
        (contDiffAt_infty.1 h₀ 1) (fun z hz => (hn hz).2)
    · exact (hn hy).2

theorem actual_two_chart_primitive_iff_only_second_origin_smoothness
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) {Ω₁ Ω₂ : X → AltTwo}
    (h₁ : ContDiff ℝ ∞ Ω₁) (hc₁ : ∀ x, actualCoordinateExteriorTwo Ω₁ x = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂) :
    Nonempty (ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂) ↔ ContDiffAt ℝ ∞ Ω₂ 0 :=
  ⟨fun ⟨P⟩ => (actual_primitive_chart_pair_has_smooth_closed_two_chart_data P).second_smooth.contDiffAt,
    fun h₀ => ⟨actual_closed_s3_two_chart_primitive_no_auxiliary_inputs s hs ht
      (actual_closed_two_chart_data_from_only_second_origin_smoothness s hs ht h₁ hc₁ h h₀)⟩⟩

#print axioms actual_coordinate_exterior_one_is_smooth_at
#print axioms actual_coordinate_exterior_one_is_closed_at
#print axioms actual_opposite_two_form_is_literal_reverse_pullback
#print axioms actual_closed_first_two_form_forces_second_smooth_closed_off_origin
#print axioms actual_two_form_exterior_at_origin_from_true_puncture
#print axioms actual_closed_two_chart_data_from_only_second_origin_smoothness
#print axioms actual_two_chart_primitive_iff_only_second_origin_smoothness
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_s3_one_pole_data_has_smooth_native_covector
    {ΩN ΩS : X → AltTwo}
    (hN : ContDiff ℝ ∞ ΩN) (hcN : ∀ x, actualCoordinateExteriorTwo ΩN x = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS)
    (h₀ : ContDiffAt ℝ ∞ ΩS 0) :
    ∃ α : NativeCotangentField,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α) ∧
      (∀ x, actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign) x = ΩN x) ∧
      (∀ y, actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign) y = ΩS y) :=
  actual_s3_closed_two_chart_data_has_smooth_native_covector
    (actual_closed_two_chart_data_from_only_second_origin_smoothness
      1 actualNorthSign actualSouthSign hN hcN h h₀)

#print axioms actual_s3_one_pole_data_has_smooth_native_covector
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
