import CannasHarness.Chapter25ActualHopfNativeFibreDivision

/-! The actual division gives the principal action graph on the literal
same-fibre relation of the original round Hopf map. Its native charts
give the smooth pullback criterion in terms of the two original projections,
proved using the open ambient smooth division, not by assuming corestriction
to the relation is already smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeFibreProduct
open Set Function Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision

attribute [local instance] actualHopfRadianGroupChartedSpace hopfS3ChartedSpace
  actualHopfRadianGroup_isManifold hopfS3_real_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IJ" => ModelWithCorners.prod IT IR
local notation "ITT" => ModelWithCorners.prod IT IT
local notation "HJ" => ModelProd X3 ℝ

/-- This is the subtype of the original total-space product with its
existing subspace topology, not an abstract replacement total space. -/
abbrev ActualHopfFibrePair := ↥actualHopfSameFibre

private theorem actualHopfRotate_second_contMDiff :
    ContMDiff IJ IT ∞ (fun p : HopfS3 × RadianGroup => rotate p.2 p.1) :=
  actualHopfRotate_joint_contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- The original action graph is a homeomorphism from the total space
times the original radian group onto the actual same-fibre relation. -/
def actualHopfFibrePairHomeomorph : (HopfS3 × RadianGroup) ≃ₜ ActualHopfFibrePair where
  toFun p := ⟨(p.1,rotate p.2 p.1),(actualHopfRound_rotation p.2 p.1).symm⟩
  invFun p := (p.val.1,actualHopfDivision p.val)
  left_inv p := Prod.ext rfl (actualHopfDivision_on_rotate p.1 p.2)
  right_inv p := Subtype.ext (Prod.ext rfl (actualHopfDivision_sends_and_unique p.val p.property).1)
  continuous_toFun :=
    (continuous_fst.prodMk actualHopfRotate_second_contMDiff.continuous).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      actualHopfDivision_contMDiffOn_sameFibre.continuousOn.restrict

def actualHopfFibrePairChart
    (e : OpenPartialHomeomorph (HopfS3 × RadianGroup) HJ) :
    OpenPartialHomeomorph ActualHopfFibrePair HJ :=
  actualHopfFibrePairHomeomorph.symm.transOpenPartialHomeomorph e

@[implicit_reducible]
def actualHopfFibrePairChartedSpace : ChartedSpace HJ ActualHopfFibrePair where
  atlas := {c | ∃ e ∈ atlas HJ (HopfS3 × RadianGroup), c = actualHopfFibrePairChart e}
  chartAt p := actualHopfFibrePairChart (chartAt HJ (actualHopfFibrePairHomeomorph.symm p))
  mem_chart_source p := mem_chart_source HJ (actualHopfFibrePairHomeomorph.symm p)
  chart_mem_atlas p := ⟨_, chart_mem_atlas HJ (actualHopfFibrePairHomeomorph.symm p),rfl⟩

attribute [local instance] actualHopfFibrePairChartedSpace

theorem actualHopfFibrePairChart_overlap
    (e f : OpenPartialHomeomorph (HopfS3 × RadianGroup) HJ) :
    (actualHopfFibrePairChart e).symm.trans (actualHopfFibrePairChart f) = e.symm.trans f := by
  rw [actualHopfFibrePairChart,actualHopfFibrePairChart,
    Homeomorph.transOpenPartialHomeomorph_eq_trans,Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  simp only [OpenPartialHomeomorph.trans_assoc]
  congr 1
  rw [← OpenPartialHomeomorph.trans_assoc,← Homeomorph.symm_toOpenPartialHomeomorph,
    ← Homeomorph.trans_toOpenPartialHomeomorph,Homeomorph.symm_trans_self,
    Homeomorph.refl_toOpenPartialHomeomorph,OpenPartialHomeomorph.refl_trans]

theorem actualHopfFibrePair_isManifold : IsManifold IJ ∞ ActualHopfFibrePair := by
  letI : HasGroupoid ActualHopfFibrePair (contDiffGroupoid ∞ IJ) :=
    ⟨by
      intro e f he hf
      change (∃ e₀ ∈ atlas HJ (HopfS3 × RadianGroup), e = actualHopfFibrePairChart e₀) at he
      change (∃ f₀ ∈ atlas HJ (HopfS3 × RadianGroup), f = actualHopfFibrePairChart f₀) at hf
      obtain ⟨e₀,he₀,rfl⟩ := he
      obtain ⟨f₀,hf₀,rfl⟩ := hf
      rw [actualHopfFibrePairChart_overlap]
      exact StructureGroupoid.compatible (contDiffGroupoid ∞ IJ) he₀ hf₀⟩
  exact IsManifold.mk' IJ ∞ ActualHopfFibrePair

attribute [local instance] actualHopfFibrePair_isManifold

theorem actualHopfFibrePair_extChart_apply (p q : ActualHopfFibrePair) :
    extChartAt IJ p q =
      extChartAt IJ (actualHopfFibrePairHomeomorph.symm p) (actualHopfFibrePairHomeomorph.symm q) :=
  rfl

theorem actualHopfFibrePair_extChart_symm_apply (p : ActualHopfFibrePair) (y : X3 × ℝ) :
    (extChartAt IJ p).symm y =
      actualHopfFibrePairHomeomorph ((extChartAt IJ (actualHopfFibrePairHomeomorph.symm p)).symm y) :=
  rfl

private theorem actualHopfFibrePairHomeomorph_contMDiff :
    ContMDiff IJ IJ ∞ actualHopfFibrePairHomeomorph := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨actualHopfFibrePairHomeomorph.continuous.continuousAt,?_⟩
  have h : (extChartAt IJ (actualHopfFibrePairHomeomorph p) ∘ actualHopfFibrePairHomeomorph ∘
      (extChartAt IJ p).symm) =ᶠ[𝓝[range IJ] (extChartAt IJ p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := IJ) p] with y hy
    simp only [Function.comp_apply,actualHopfFibrePair_extChart_apply,Homeomorph.symm_apply_apply,
      id_eq]
    exact (extChartAt IJ p).right_inv hy
  exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem h
    ⟨chartAt HJ p p,rfl⟩

private theorem actualHopfFibrePairHomeomorph_symm_contMDiff :
    ContMDiff IJ IJ ∞ actualHopfFibrePairHomeomorph.symm := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨actualHopfFibrePairHomeomorph.symm.continuous.continuousAt,?_⟩
  have h : (extChartAt IJ (actualHopfFibrePairHomeomorph.symm p) ∘ actualHopfFibrePairHomeomorph.symm ∘
      (extChartAt IJ p).symm) =ᶠ[𝓝[range IJ] (extChartAt IJ p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := IJ) p] with y hy
    simp only [Function.comp_apply,actualHopfFibrePair_extChart_symm_apply,Homeomorph.symm_apply_apply,
      id_eq]
    have hh := (extChartAt IJ p).right_inv hy
    rw [actualHopfFibrePair_extChart_symm_apply,actualHopfFibrePair_extChart_apply,
      Homeomorph.symm_apply_apply] at hh
    exact hh
  exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem h
    ⟨chartAt HJ p p,rfl⟩

/-- The original action graph itself, with the native topology retained. -/
def actualHopfFibrePairDiffeomorph :
    Diffeomorph IJ IJ (HopfS3 × RadianGroup) ActualHopfFibrePair ∞ where
  toEquiv := actualHopfFibrePairHomeomorph.toEquiv
  contMDiff_toFun := actualHopfFibrePairHomeomorph_contMDiff
  contMDiff_invFun := actualHopfFibrePairHomeomorph_symm_contMDiff

theorem actualHopfFibrePairDiffeomorph_val (z : HopfS3) (g : RadianGroup) :
    (actualHopfFibrePairDiffeomorph (z,g)).val = (z,rotate g z) := rfl

theorem actualHopfFibrePairDiffeomorph_inverse (p : ActualHopfFibrePair) :
    actualHopfFibrePairDiffeomorph.symm p = (p.val.1,actualHopfDivision p.val) := rfl

/-- The inclusion into the actual ambient product is indeed smooth. -/
theorem actualHopfFibrePair_val_contMDiff :
    ContMDiff IJ ITT ∞ (fun p : ActualHopfFibrePair => p.val) := by
  have h : ContMDiff IJ ITT ∞ (fun q : HopfS3 × RadianGroup => (q.1,rotate q.2 q.1)) :=
    contMDiff_fst.prodMk actualHopfRotate_second_contMDiff
  have h' := h.comp actualHopfFibrePairHomeomorph_symm_contMDiff
  have he : (fun q : HopfS3 × RadianGroup => (q.1,rotate q.2 q.1)) ∘
      actualHopfFibrePairHomeomorph.symm = fun p : ActualHopfFibrePair => p.val := by
    funext p
    exact congrArg Subtype.val (actualHopfFibrePairHomeomorph.apply_symm_apply p)
  exact he ▸ h'

section Test
variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  (IN : ModelWithCorners ℝ EN HN)

/-- A map into the literal same-fibre relation is smooth exactly when
both original coordinate maps are smooth. The reverse uses the C∞
division on its actual nonzero open ambient neighborhood. -/
theorem actualHopfFibrePair_contMDiff_iff (f : N → ActualHopfFibrePair) :
    ContMDiff IN IJ ∞ f ↔
      ContMDiff IN IT ∞ (fun x => (f x).val.1) ∧
      ContMDiff IN IT ∞ (fun x => (f x).val.2) := by
  constructor
  · intro hf
    have h := actualHopfFibrePair_val_contMDiff.comp hf
    exact ⟨contMDiff_fst.comp h,contMDiff_snd.comp h⟩
  · rintro ⟨h₁,h₂⟩
    have h : ContMDiff IN ITT ∞ (fun x => (f x).val) := h₁.prodMk h₂
    have hd : ContMDiff IN IR ∞ (fun x => actualHopfDivision (f x).val) :=
      actualHopfDivision_contMDiffOn_open.comp_contMDiff h
        (fun x => actualHopfSameFibre_subset_divisionOpen (f x).property)
    have hc : ContMDiff IN IJ ∞ (fun x => actualHopfFibrePairHomeomorph.symm (f x)) :=
      h₁.prodMk hd
    have hcf := actualHopfFibrePairHomeomorph_contMDiff.comp hc
    have he : actualHopfFibrePairHomeomorph ∘ (fun x => actualHopfFibrePairHomeomorph.symm (f x)) = f :=
      funext fun x => actualHopfFibrePairHomeomorph.apply_symm_apply (f x)
    exact he ▸ hcf
end Test

#print axioms actualHopfFibrePairHomeomorph
#print axioms actualHopfFibrePairChart_overlap
#print axioms actualHopfFibrePair_isManifold
#print axioms actualHopfFibrePairDiffeomorph
#print axioms actualHopfFibrePairDiffeomorph_val
#print axioms actualHopfFibrePairDiffeomorph_inverse
#print axioms actualHopfFibrePair_val_contMDiff
#print axioms actualHopfFibrePair_contMDiff_iff
end CannasHarness.Chapter25ActualHopfNativeFibreProduct
