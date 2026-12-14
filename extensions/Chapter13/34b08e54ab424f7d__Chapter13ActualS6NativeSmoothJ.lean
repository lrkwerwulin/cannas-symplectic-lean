import CannasHarness.Chapter13ActualS6NativeJCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Actual smooth native almost-complex field on the original round S⁶

The literal chart expressions of the intrinsic fiber endomorphism give a smooth
section of the true continuous-linear Hom bundle of the native tangent bundle.
Evaluation along the true projection then gives a smooth tangent-bundle self-map.
No integrability is stated.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter13ActualSixSphere

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace

local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "ITS6" => ModelWithCorners.prod IS6 𝓘(ℝ,ActualS6Model)

local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

abbrev ActualS6EndModel := ActualS6Model →L[ℝ] ActualS6Model
abbrev ActualS6NativeEndTotal :=
  Bundle.TotalSpace ActualS6EndModel
    (fun x : ActualS6 => ActualNativeS6Tangent x →L[ℝ] ActualNativeS6Tangent x)

local notation "IENDS6" => ModelWithCorners.prod IS6 𝓘(ℝ,ActualS6EndModel)

abbrev ActualS6NativeTangentBundle := TangentBundle IS6 ActualS6

/-- The actual section of the tangent continuous-linear endomorphism bundle. -/
def actualS6NativeJSection (x : ActualS6) : ActualS6NativeEndTotal :=
  Bundle.TotalSpace.mk' ActualS6EndModel x (actualS6NativeJ x)

/-- The actual Hom-bundle coefficient from its canonical pointwise chart is
the independently proved smooth coefficient on the corresponding genuine chart. -/
theorem actual_s6_native_J_hom_coords (x y : ActualS6) (s : ℝ) (hs : s^2=1)
    (hChart : chartAt ActualS6Model x = actualS6Stereo s hs)
    (hy : y ∈ (chartAt ActualS6Model x).source) :
    ContinuousLinearMap.inCoordinates ActualS6Model (TangentSpace IS6)
      ActualS6Model (TangentSpace IS6) x y x y (actualS6NativeJ y) =
      actualS6NativeJChartCoeff s ((chartAt ActualS6Model x) y) := by
  have hF : (extChartAt IS6 x : ActualS6 → ActualS6Model) =
      (actualS6Stereo s hs : ActualS6 → ActualS6Model) := by
    simp only [extChartAt_coe, hChart, modelWithCornersSelf_coe, Function.id_comp]
  have hR : ((extChartAt IS6 x).symm : ActualS6Model → ActualS6) =
      ((actualS6Stereo s hs).symm : ActualS6Model → ActualS6) := by
    simp only [extChartAt_coe_symm, hChart, modelWithCornersSelf_coe_symm, Function.comp_id]
  have h := inTangentCoordinates_eq_mfderiv_comp (I := IS6) (I' := IS6)
    (f := fun z : ActualS6 => z) (g := fun z : ActualS6 => z)
    (ϕ := actualS6NativeJ) (x₀ := x) (x := y) hy hy
  rw [hF, hR, show Set.range IS6 = (Set.univ : Set ActualS6Model) by simp, mfderivWithin_univ] at h
  rw [hChart]
  exact h.trans (actual_s6_native_J_true_chart_eq s hs y (hChart ▸ hy))

/-- Genuine global smoothness of the same section, with the stock Hom bundle
on the actual tangent bundle, not a coordinate-only assertion. -/
theorem actual_s6_native_J_section_smooth :
    ContMDiff IS6 IENDS6 ∞ actualS6NativeJSection := by
  intro x
  apply (contMDiffAt_hom_bundle (F₁ := ActualS6Model) (F₂ := ActualS6Model)
    (E₁ := TangentSpace IS6) (E₂ := TangentSpace IS6) actualS6NativeJSection).2
  refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨s,hs,hChart⟩ := actual_s6_stereo_chartAt_comes_from_charts x
  have ho : (chartAt ActualS6Model x).source ∈ 𝓝 x :=
    (chartAt ActualS6Model x).open_source.mem_nhds (mem_chart_source ActualS6Model x)
  have hc : ContMDiffAt IS6 IS6 ∞ (chartAt ActualS6Model x : ActualS6 → ActualS6Model) x :=
    (contMDiffOn_chart (I := IS6) (n := ∞)).contMDiffAt ho
  have hC : ContMDiffAt IS6 𝓘(ℝ,ActualS6EndModel) ∞
      (fun y : ActualS6 => actualS6NativeJChartCoeff s ((chartAt ActualS6Model x) y)) x :=
    (actual_s6_native_J_chart_coeff_smooth s hs).contDiffAt.contMDiffAt.comp x hc
  apply hC.congr_of_eventuallyEq
  filter_upwards [ho] with y hy
  exact actual_s6_native_J_hom_coords x y s hs hChart hy

/-- Evaluation on the literal tangent bundle, covering the actual identity base map. -/
def actualS6NativeJTotal (v : ActualS6NativeTangentBundle) : ActualS6NativeTangentBundle :=
  Bundle.TotalSpace.mk' ActualS6Model v.1 (actualS6NativeJ v.1 v.2)

theorem actual_s6_native_J_total_smooth : ContMDiff ITS6 ITS6 ∞ actualS6NativeJTotal := by
  have hP : ContMDiff ITS6 IS6 ∞ (fun v : ActualS6NativeTangentBundle => v.1) :=
    Bundle.contMDiff_proj (F := ActualS6Model) (IB := IS6) (n := ∞) (TangentSpace IS6)
  have hJ : ContMDiff ITS6 IENDS6 ∞ (fun v : ActualS6NativeTangentBundle =>
      (Bundle.TotalSpace.mk' ActualS6EndModel v.1 (actualS6NativeJ v.1) :
        ActualS6NativeEndTotal)) :=
    actual_s6_native_J_section_smooth.comp hP
  have hId : ContMDiff ITS6 ITS6 ∞ (fun v : ActualS6NativeTangentBundle =>
      (Bundle.TotalSpace.mk' ActualS6Model v.1 v.2 : ActualS6NativeTangentBundle)) := contMDiff_id
  exact ContMDiff.clm_bundle_apply (F₁ := ActualS6Model) (F₂ := ActualS6Model)
    (E₁ := TangentSpace IS6) (E₂ := TangentSpace IS6)
    (b := fun v : ActualS6NativeTangentBundle => v.1)
    (v := fun v => v.2) (ϕ := fun v => actualS6NativeJ v.1) hJ hId

theorem actual_s6_native_J_total_base (v : ActualS6NativeTangentBundle) :
    (actualS6NativeJTotal v).1 = v.1 := rfl

theorem actual_s6_native_J_total_square (v : ActualS6NativeTangentBundle) :
    actualS6NativeJTotal (actualS6NativeJTotal v) = Bundle.TotalSpace.mk' ActualS6Model v.1 (-v.2) := by
  rcases v with ⟨x,w⟩
  exact congrArg (fun z : ActualNativeS6Tangent x =>
    (Bundle.TotalSpace.mk' ActualS6Model x z : ActualS6NativeTangentBundle))
    (actual_s6_native_J_square x w)

#print axioms actualS6NativeJSection
#print axioms actual_s6_native_J_hom_coords
#print axioms actual_s6_native_J_section_smooth
#print axioms actualS6NativeJTotal
#print axioms actual_s6_native_J_total_smooth
#print axioms actual_s6_native_J_total_base
#print axioms actual_s6_native_J_total_square
end CannasHarness.Chapter13ActualSixSphere
