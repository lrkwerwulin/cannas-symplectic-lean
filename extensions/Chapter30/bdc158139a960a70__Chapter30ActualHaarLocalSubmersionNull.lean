import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure

/-! Coordinate-local regular-source null preimages. The Euclidean
volume wrapper and the original Liouville replay are not inputs: the
source and target Haar measures are the actual arbitrary ones supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Filter Topology MeasureTheory Measure
open scoped ContDiff ENNReal
namespace CannasHarness.Smooth.Ch30DirectRegularSource

open CannasHarness.Smooth.Ch30BookCircle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Actual rank stability on the existing coordinates: the real
increase in freedom is no global regularity assumption. -/
theorem actual_fderiv_surjective_locus_open_in_open
    (g : E → F) (V : Set E) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) :
    IsOpen (V ∩ {x | Surjective (fderiv ℝ g x)}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨J,hJ⟩ := (fderiv ℝ g x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hx.2)
  let W : Set (F →L[ℝ] F) := {L | ∃ a : F ≃L[ℝ] F, a.toContinuousLinearMap=L}
  have hC : ContinuousAt (fun y => (fderiv ℝ g y).comp J) x :=
    ((hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hx.1)).clm_comp
      continuousAt_const
  have hW : W ∈ 𝓝 ((fderiv ℝ g x).comp J) := by
    rw [hJ]
    exact (ContinuousLinearEquiv.refl ℝ F).nhds
  filter_upwards [hV.mem_nhds hx.1, hC.preimage_mem_nhds hW] with y hy hWF
  refine ⟨hy,?_⟩
  obtain ⟨L,hL⟩ := hWF
  intro a
  obtain ⟨b,hB⟩ := L.surjective a
  exact ⟨J b,(congrArg (fun A : F →L[ℝ] F => A b) hL).symm.trans hB⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

/-- Haar-null preimages under a genuine surjective real linear map
for ANY two original Haar normalizations, including a zero-dimensional
target and an infinite Haar measure of the kernel. -/
theorem actual_haar_surjective_linear_preimage_null
    (D : E →L[ℝ] F) (hD : Surjective D)
    (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (N : Set F) (hNm : MeasurableSet N) (hN0 : ν N = 0) :
    κ (D ⁻¹' N)=0 := by
  let K := LinearMap.ker D.toLinearMap
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let κK : Measure K := Measure.addHaar
  let P : Measure (F×K) := ν.prod κK
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hD
  letI : Measure.IsAddHaarMeasure κK := inferInstance
  letI : Measure.IsAddHaarMeasure P := inferInstance
  letI : Measure.IsAddHaarMeasure (κ.map L) := L.isAddHaarMeasure_map κ
  have hp : P (N×ˢ(univ:Set K))=0 := by
    change (ν.prod κK) (N×ˢ(univ:Set K))=0
    rw [Measure.prod_prod,hN0,zero_mul]
  have hM : (κ.map L) (N×ˢ(univ:Set K))=0 := by
    rw [isAddLeftInvariant_eq_smul (κ.map L) P,Measure.smul_apply,hp,smul_zero]
  rw [Measure.map_apply L.continuous.measurable (hNm.prod MeasurableSet.univ)] at hM
  convert hM using 2
  ext y
  change D y∈N ↔ ((L y).1∈N ∧ (L y).2∈(univ:Set K))
  simp only [hL, mem_univ, and_true]

/-- Actual IFT neighborhood, uniform over every null Borel target test.
No global rank hypothesis and no source volume re-normalization. -/
theorem actual_regular_coordinate_haar_null_preimages_locally
    (g : E → F) (V : Set E) (hV : IsOpen V) (x : E) (hx : x∈V)
    (hg : ContDiffOn ℝ ∞ g V) (hDx : Surjective (fderiv ℝ g x))
    (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    ∃ W : Set E, IsOpen W ∧ x∈W ∧ W⊆V ∧
      ∀ N : Set F, MeasurableSet N → ν N=0 → κ (W∩g ⁻¹' N)=0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := fderiv ℝ g x
  obtain ⟨a,ha,ha0,hInv,hShape⟩ :=
    actual_submersion_C1_projection_in_same_model g x (hg.contDiffAt (hV.mem_nhds hx)) hDx
  obtain ⟨Q,hQ,hCQ⟩ := hInv.contDiffOn (m:=1) le_rfl (by simp)
  obtain ⟨U,hUQ,hU,hU0⟩ := mem_nhds_iff.mp hQ
  let Y := a.target ∩ U
  let W := (a.source ∩ a ⁻¹' Y)∩V
  have hY : IsOpen Y := a.open_target.inter hU
  have hY0 : (0:E)∈Y := ⟨ha0 ▸ a.map_source ha,hU0⟩
  have hW : IsOpen W := (a.isOpen_inter_preimage hY).inter hV
  have hxW : x∈W := ⟨⟨ha,show a x∈Y from ha0.symm ▸ hY0⟩,hx⟩
  refine ⟨W,hW,hxW,inter_subset_right,?_⟩
  intro N hNm hN
  let N₀ : Set F := (fun t : F => g x+t) ⁻¹' N
  have hN₀m : MeasurableSet N₀ := measurable_const_add (g x) hNm
  have hN₀ : ν N₀=0 := by
    rw [←Measure.map_apply (measurable_const_add (g x)) hNm,
      (measurePreserving_add_left ν (g x)).map_eq,hN]
  let S := Y∩D ⁻¹' N₀
  have hS : κ S=0 := measure_mono_null inter_subset_right
    (actual_haar_surjective_linear_preimage_null D hDx κ ν N₀ hN₀m hN₀)
  have hd : DifferentiableOn ℝ a.symm S := by
    intro y hy
    have hC1 : ContDiffOn ℝ 1 a.symm Y := hCQ.mono (fun _ hv => hUQ hv.2)
    exact ((hC1.contDiffAt (hY.mem_nhds hy.1)).differentiableAt_one).differentiableWithinAt
  have hn : κ (a.symm '' S)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero κ hd hS
  apply measure_mono_null _ hn
  rintro y ⟨hy,hyN⟩
  have hp : D (a y)∈N₀ := by
    change g x+D (a y)∈N
    rw [←hShape y]
    exact hyN
  exact ⟨a y,⟨hy.1.2,hp⟩,a.left_inv hy.1.1⟩

#print axioms actual_fderiv_surjective_locus_open_in_open
#print axioms actual_haar_surjective_linear_preimage_null
#print axioms actual_regular_coordinate_haar_null_preimages_locally
end CannasHarness.Smooth.Ch30DirectRegularSource
