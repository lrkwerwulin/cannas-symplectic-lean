import CannasHarness.Chapter13ActualS2InducedJ
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! The actual atlas-induced operator is smooth on the actual native real
tangent Hom bundle, since its coefficient is exactly multiplication by i
in each of the literal stereographic charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter13ActualTwoSphere

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local notation "IS2" => 𝓘(ℝ,ℂ)
local notation "IHolS2" => 𝓘(ℂ,ℂ)
local instance : IsManifold IS2 ∞ BookRoundSphere := bookRoundSphere_real_isManifold

abbrev ActualS2EndModel := ℂ →L[ℝ] ℂ
abbrev ActualS2EndTotal :=
  Bundle.TotalSpace ActualS2EndModel
    (fun x : BookRoundSphere => ActualS2Tangent x →L[ℝ] ActualS2Tangent x)

local notation "IEndS2" => ModelWithCorners.prod IS2 𝓘(ℝ,ActualS2EndModel)
local notation "ITS2" => ModelWithCorners.prod IS2 𝓘(ℝ,ℂ)

abbrev ActualS2TangentBundle := TangentBundle IS2 BookRoundSphere

def actualS2NativeJSection (x : BookRoundSphere) : ActualS2EndTotal :=
  Bundle.TotalSpace.mk' ActualS2EndModel x (actualS2NativeJ x)

/-- The literal canonical Hom-bundle coordinate is the constant real-linear
operator of multiplication by i, even when the base and running point differ. -/
theorem actual_s2_native_J_hom_coefficient (x y : BookRoundSphere)
    (hy : y ∈ (chartAt ℂ x).source) :
    ContinuousLinearMap.inCoordinates ℂ (TangentSpace IS2) ℂ (TangentSpace IS2)
      x y x y (actualS2NativeJ y) = actualS2MulI := by
  have hF : (extChartAt IS2 x : BookRoundSphere → ℂ) =
      (chartAt ℂ x : BookRoundSphere → ℂ) := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  have hR : ((extChartAt IS2 x).symm : ℂ → BookRoundSphere) =
      ((chartAt ℂ x).symm : ℂ → BookRoundSphere) := by
    simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  have h := inTangentCoordinates_eq_mfderiv_comp (I := IS2) (I' := IS2)
    (f := fun z : BookRoundSphere => z) (g := fun z : BookRoundSphere => z)
    (ϕ := actualS2NativeJ) (x₀ := x) (x := y) hy hy
  rw [hF, hR, show Set.range IS2 = (Set.univ : Set ℂ) by simp, mfderivWithin_univ] at h
  refine h.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv IS2 IS2 (chartAt ℂ x) y
    (actualS2NativeJ y (mfderiv IS2 IS2 (chartAt ℂ x).symm ((chartAt ℂ x) y) v)) =
      actualS2MulI v
  rw [actual_s2_chart_induces_native_J (chartAt ℂ x) (chart_mem_atlas ℂ x) y hy,
      actual_s2_chart_right_inverse (chartAt ℂ x) (chart_mem_atlas ℂ x) y hy]

theorem actual_s2_native_J_section_smooth :
    ContMDiff IS2 IEndS2 ∞ actualS2NativeJSection := by
  intro x
  apply (contMDiffAt_hom_bundle (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := TangentSpace IS2) (E₂ := TangentSpace IS2) actualS2NativeJSection).2
  refine ⟨contMDiffAt_id, ?_⟩
  have ho : (chartAt ℂ x).source ∈ 𝓝 x :=
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  have hc : ContMDiffAt IS2 𝓘(ℝ,ActualS2EndModel) ∞
      (fun _ : BookRoundSphere => actualS2MulI) x := contMDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [ho] with y hy
  exact actual_s2_native_J_hom_coefficient x y hy

def actualS2NativeJTotal (v : ActualS2TangentBundle) : ActualS2TangentBundle :=
  Bundle.TotalSpace.mk' ℂ v.1 (actualS2NativeJ v.1 v.2)

theorem actual_s2_native_J_total_smooth : ContMDiff ITS2 ITS2 ∞ actualS2NativeJTotal := by
  have hP : ContMDiff ITS2 IS2 ∞ (fun v : ActualS2TangentBundle => v.1) :=
    Bundle.contMDiff_proj (F := ℂ) (IB := IS2) (n := ∞) (TangentSpace IS2)
  have hJ : ContMDiff ITS2 IEndS2 ∞ (fun v : ActualS2TangentBundle =>
      (Bundle.TotalSpace.mk' ActualS2EndModel v.1 (actualS2NativeJ v.1) :
        ActualS2EndTotal)) := actual_s2_native_J_section_smooth.comp hP
  have hId : ContMDiff ITS2 ITS2 ∞ (fun v : ActualS2TangentBundle =>
      (Bundle.TotalSpace.mk' ℂ v.1 v.2 : ActualS2TangentBundle)) := contMDiff_id
  exact ContMDiff.clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := TangentSpace IS2) (E₂ := TangentSpace IS2)
    (b := fun v : ActualS2TangentBundle => v.1)
    (v := fun v => v.2) (ϕ := fun v => actualS2NativeJ v.1) hJ hId

/-- Smooth real charts and inverses, with the exact local inducing equation.
The complex manifold is the same charted space, not a transplanted model
whose relation to the original real tangent has been left open. -/
theorem actual_s2_complex_atlas_induces_smooth_native_J :
    IsManifold IHolS2 ∞ BookRoundSphere ∧
    ∀ e : OpenPartialHomeomorph BookRoundSphere ℂ, e ∈ atlas ℂ BookRoundSphere →
      ContMDiffOn IS2 IS2 ∞ e e.source ∧ ContMDiffOn IS2 IS2 ∞ e.symm e.target ∧
      ∀ x ∈ e.source, ∀ v : ActualS2Tangent x,
        mfderiv IS2 IS2 e x (actualS2NativeJ x v) = actualS2MulI (mfderiv IS2 IS2 e x v) := by
  refine ⟨bookRoundSphere_complex_isManifold, fun e he => ?_⟩
  have hm : e ∈ IsManifold.maximalAtlas IS2 ∞ BookRoundSphere :=
    IsManifold.subset_maximalAtlas he
  exact ⟨contMDiffOn_of_mem_maximalAtlas hm, contMDiffOn_symm_of_mem_maximalAtlas hm,
    actual_s2_chart_induces_native_J e he⟩

#print axioms actualS2NativeJSection
#print axioms actual_s2_native_J_hom_coefficient
#print axioms actual_s2_native_J_section_smooth
#print axioms actualS2NativeJTotal
#print axioms actual_s2_native_J_total_smooth
#print axioms actual_s2_complex_atlas_induces_smooth_native_J
end CannasHarness.Chapter13ActualTwoSphere
