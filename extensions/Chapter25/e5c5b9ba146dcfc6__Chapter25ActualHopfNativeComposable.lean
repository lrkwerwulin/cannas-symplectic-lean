import CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

/-! Native geometry of the exact original subspace of composable Hopf
arrows, with no choice of cap. Its coordinates are the first actual arrow
and the unique original phase of the second arrow. In those coordinates,
the genuine composition uses the already checked original multiplication. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeComposable
open Set Function Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace
  actualHopfFibrePairChartedSpace actualHopfRadianGroup_isManifold actualHopfFibrePair_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => ModelWithCorners.prod IT IR
local notation "IK" => ModelWithCorners.prod IJ IR
local notation "HK" => ModelProd (ModelProd X3 ℝ) ℝ
local notation "A" => ActualHopfFibrePair
local notation "C" => ActualHopfComposable
local notation "B" => (A × RadianGroup)

private def hopfNextArrow (q : B) : A :=
  actualHopfFibrePairDiffeomorph (actualHopfArrowTarget q.1,q.2)

private theorem hopfNextArrow_contMDiff : ContMDiff IK IJ ∞ hopfNextArrow :=
  actualHopfFibrePairDiffeomorph.contMDiff_toFun.comp
    ((actualHopfArrowTarget_contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

private theorem hopfNextArrow_phase (q : B) : actualHopfArrowPhase (hopfNextArrow q) = q.2 := by
  change actualHopfDivision (actualHopfFibrePairDiffeomorph (actualHopfArrowTarget q.1,q.2)).val = _
  rw [actualHopfFibrePairDiffeomorph_val,actualHopfDivision_on_rotate]

/-- Gives the actual subtype of composable original arrows its
product-model coordinates, without changing the subspace topology. -/
def actualHopfComposableHomeomorph : B ≃ₜ C where
  toFun q := ⟨(q.1,hopfNextArrow q),rfl⟩
  invFun c := (c.val.1,actualHopfArrowPhase c.val.2)
  left_inv q := Prod.ext rfl (hopfNextArrow_phase q)
  right_inv c := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · change actualHopfFibrePairDiffeomorph (actualHopfArrowTarget c.val.1,actualHopfArrowPhase c.val.2) = c.val.2
      have hc : (actualHopfArrowTarget c.val.1,actualHopfArrowPhase c.val.2) =
          actualHopfFibrePairDiffeomorph.symm c.val.2 := by
        rw [actualHopfFibrePairDiffeomorph_inverse]
        exact Prod.ext c.property rfl
      rw [hc,Diffeomorph.apply_symm_apply]
  continuous_toFun := (continuous_fst.prodMk hopfNextArrow_contMDiff.continuous).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (actualHopfArrowPhase_contMDiff.continuous.comp (continuous_snd.comp continuous_subtype_val))

def actualHopfComposableChart (e : OpenPartialHomeomorph B HK) : OpenPartialHomeomorph C HK :=
  actualHopfComposableHomeomorph.symm.transOpenPartialHomeomorph e

@[implicit_reducible]
def actualHopfComposableChartedSpace : ChartedSpace HK C where
  atlas := {c | ∃ e ∈ atlas HK B, c = actualHopfComposableChart e}
  chartAt c := actualHopfComposableChart (chartAt HK (actualHopfComposableHomeomorph.symm c))
  mem_chart_source c := mem_chart_source HK (actualHopfComposableHomeomorph.symm c)
  chart_mem_atlas c := ⟨_,chart_mem_atlas HK (actualHopfComposableHomeomorph.symm c),rfl⟩

attribute [local instance] actualHopfComposableChartedSpace

theorem actualHopfComposableChart_overlap (e f : OpenPartialHomeomorph B HK) :
    (actualHopfComposableChart e).symm.trans (actualHopfComposableChart f) = e.symm.trans f := by
  rw [actualHopfComposableChart,actualHopfComposableChart,
    Homeomorph.transOpenPartialHomeomorph_eq_trans,Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  simp only [OpenPartialHomeomorph.trans_assoc]
  congr 1
  rw [← OpenPartialHomeomorph.trans_assoc,← Homeomorph.symm_toOpenPartialHomeomorph,
    ← Homeomorph.trans_toOpenPartialHomeomorph,Homeomorph.symm_trans_self,
    Homeomorph.refl_toOpenPartialHomeomorph,OpenPartialHomeomorph.refl_trans]

theorem actualHopfComposable_isManifold : IsManifold IK ∞ C := by
  letI : HasGroupoid C (contDiffGroupoid ∞ IK) :=
    ⟨by
      intro e f he hf
      change (∃ e₀ ∈ atlas HK B, e = actualHopfComposableChart e₀) at he
      change (∃ f₀ ∈ atlas HK B, f = actualHopfComposableChart f₀) at hf
      obtain ⟨e₀,he₀,rfl⟩ := he
      obtain ⟨f₀,hf₀,rfl⟩ := hf
      rw [actualHopfComposableChart_overlap]
      exact StructureGroupoid.compatible (contDiffGroupoid ∞ IK) he₀ hf₀⟩
  exact IsManifold.mk' IK ∞ C

theorem actualHopfComposable_extChart_apply (p q : C) :
    extChartAt IK p q =
      extChartAt IK (actualHopfComposableHomeomorph.symm p) (actualHopfComposableHomeomorph.symm q) :=
  rfl

theorem actualHopfComposable_extChart_symm_apply (p : C) (y : (X3 × ℝ) × ℝ) :
    (extChartAt IK p).symm y =
      actualHopfComposableHomeomorph ((extChartAt IK (actualHopfComposableHomeomorph.symm p)).symm y) :=
  rfl

private theorem actualHopfComposableHomeomorph_contMDiff :
    ContMDiff IK IK ∞ actualHopfComposableHomeomorph := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨actualHopfComposableHomeomorph.continuous.continuousAt,?_⟩
  have h : (extChartAt IK (actualHopfComposableHomeomorph p) ∘ actualHopfComposableHomeomorph ∘
      (extChartAt IK p).symm) =ᶠ[𝓝[range IK] (extChartAt IK p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := IK) p] with y hy
    simp only [Function.comp_apply,actualHopfComposable_extChart_apply,Homeomorph.symm_apply_apply,
      id_eq]
    exact (extChartAt IK p).right_inv hy
  exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem h ⟨chartAt HK p p,rfl⟩

private theorem actualHopfComposableHomeomorph_symm_contMDiff :
    ContMDiff IK IK ∞ actualHopfComposableHomeomorph.symm := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨actualHopfComposableHomeomorph.symm.continuous.continuousAt,?_⟩
  have h : (extChartAt IK (actualHopfComposableHomeomorph.symm p) ∘ actualHopfComposableHomeomorph.symm ∘
      (extChartAt IK p).symm) =ᶠ[𝓝[range IK] (extChartAt IK p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := IK) p] with y hy
    simp only [Function.comp_apply,actualHopfComposable_extChart_symm_apply,Homeomorph.symm_apply_apply,
      id_eq]
    have hh := (extChartAt IK p).right_inv hy
    rw [actualHopfComposable_extChart_symm_apply,actualHopfComposable_extChart_apply,
      Homeomorph.symm_apply_apply] at hh
    exact hh
  exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem h ⟨chartAt HK p p,rfl⟩

def actualHopfComposableDiffeomorph : Diffeomorph IK IK B C ∞ where
  toEquiv := actualHopfComposableHomeomorph.toEquiv
  contMDiff_toFun := actualHopfComposableHomeomorph_contMDiff
  contMDiff_invFun := actualHopfComposableHomeomorph_symm_contMDiff

theorem actualHopfComposableDiffeomorph_inverse (c : C) :
    actualHopfComposableDiffeomorph.symm c = (c.val.1,actualHopfArrowPhase c.val.2) := rfl

/-- Both components project smoothly to the actual manifold of arrows. -/
theorem actualHopfComposable_val_contMDiff :
    ContMDiff IK (ModelWithCorners.prod IJ IJ) ∞ (fun c : C => c.val) := by
  have h : ContMDiff IK (ModelWithCorners.prod IJ IJ) ∞ (fun q : B => (q.1,hopfNextArrow q)) :=
    contMDiff_fst.prodMk hopfNextArrow_contMDiff
  have hc := h.comp actualHopfComposableHomeomorph_symm_contMDiff
  have he : (fun q : B => (q.1,hopfNextArrow q)) ∘ actualHopfComposableHomeomorph.symm =
      fun c : C => c.val := by
    funext c
    exact congrArg Subtype.val (actualHopfComposableHomeomorph.apply_symm_apply c)
  exact he ▸ hc

section Test
variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  (IN : ModelWithCorners ℝ EN HN)

/-- Smooth tests of this literal composable subtype are precisely the
pairs of smooth tests of the original manifold of arrows. -/
theorem actualHopfComposable_contMDiff_iff (f : N → C) :
    ContMDiff IN IK ∞ f ↔
      ContMDiff IN IJ ∞ (fun x => (f x).val.1) ∧
      ContMDiff IN IJ ∞ (fun x => (f x).val.2) := by
  constructor
  · intro hf
    have h := actualHopfComposable_val_contMDiff.comp hf
    exact ⟨contMDiff_fst.comp h,contMDiff_snd.comp h⟩
  · rintro ⟨h₁,h₂⟩
    have hc : ContMDiff IN IK ∞ (fun x => actualHopfComposableHomeomorph.symm (f x)) :=
      h₁.prodMk (actualHopfArrowPhase_contMDiff.comp h₂)
    have hcf := actualHopfComposableHomeomorph_contMDiff.comp hc
    have he : actualHopfComposableHomeomorph ∘ (fun x => actualHopfComposableHomeomorph.symm (f x)) = f :=
      funext fun x => actualHopfComposableHomeomorph.apply_symm_apply (f x)
    exact he ▸ hcf
end Test

/-- In the actual product coordinates the composable-arrow multiplication
takes the source of the first arrow and multiplies the two actual phases. -/
theorem actualHopfCompose_native_formula (q : B) :
    actualHopfFibrePairDiffeomorph.symm (actualHopfArrowCompose (actualHopfComposableDiffeomorph q)) =
      (actualHopfArrowSource q.1,q.2 * actualHopfArrowPhase q.1) := by
  rw [actualHopfFibrePairDiffeomorph_inverse]
  refine Prod.ext ?_ ?_
  · rfl
  · change actualHopfArrowPhase (actualHopfArrowCompose (actualHopfComposableDiffeomorph q)) = _
    rw [actualHopfArrowPhase_comp]
    change actualHopfArrowPhase (hopfNextArrow q) * actualHopfArrowPhase q.1 = _
    rw [hopfNextArrow_phase]

theorem actualHopfArrowCompose_contMDiff : ContMDiff IK IJ ∞ actualHopfArrowCompose := by
  let f : B → HopfS3 × RadianGroup := fun q => (actualHopfArrowSource q.1,q.2 * actualHopfArrowPhase q.1)
  have hph : ContMDiff IK IR ∞ (fun q : B => q.2 * actualHopfArrowPhase q.1) :=
    actualHopfRadianGroup_mul_contMDiff.comp
      (contMDiff_snd.prodMk (actualHopfArrowPhase_contMDiff.comp contMDiff_fst))
  have hf : ContMDiff IK IJ ∞ f :=
    (actualHopfArrowSource_contMDiff.comp contMDiff_fst).prodMk hph
  have H := actualHopfFibrePairDiffeomorph.contMDiff_toFun.comp
    (hf.comp actualHopfComposableDiffeomorph.contMDiff_invFun)
  have he : actualHopfFibrePairDiffeomorph ∘ (f ∘ actualHopfComposableDiffeomorph.symm) =
      actualHopfArrowCompose := by
    funext c
    apply actualHopfFibrePairDiffeomorph.symm.injective
    change actualHopfFibrePairDiffeomorph.symm (actualHopfFibrePairDiffeomorph
      (f (actualHopfComposableDiffeomorph.symm c))) = actualHopfFibrePairDiffeomorph.symm
      (actualHopfArrowCompose c)
    rw [Diffeomorph.symm_apply_apply]
    have hh := actualHopfCompose_native_formula (actualHopfComposableDiffeomorph.symm c)
    rw [Diffeomorph.apply_symm_apply] at hh
    exact hh.symm
  exact he ▸ H

#print axioms actualHopfComposableHomeomorph
#print axioms actualHopfComposableChart_overlap
#print axioms actualHopfComposable_isManifold
#print axioms actualHopfComposableDiffeomorph
#print axioms actualHopfComposableDiffeomorph_inverse
#print axioms actualHopfComposable_val_contMDiff
#print axioms actualHopfComposable_contMDiff_iff
#print axioms actualHopfCompose_native_formula
#print axioms actualHopfArrowCompose_contMDiff
end CannasHarness.Chapter25ActualHopfNativeComposable
