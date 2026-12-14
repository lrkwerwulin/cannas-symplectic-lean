import CannasHarness.HW20ActualRowTransverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! True local transverse chart for HW20(1) on the native rectangular row
level, by the actual skew gauge and the split at the center. No quotient
or claim of global uniqueness of a gauge representative is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowGaugeSlice

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowOverlap
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "R" => Matrix ι κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ

def actualRowChosenFixedChart (A : Z) : OpenPartialHomeomorph Z M :=
  actualRowFixedChart (actualRowChooseChart A)

def actualRowChosenMatrixParameter (A : Z) : M → R :=
  rowSliceParameter (actualRowChooseChart A) ∘ (actualRowFixedModelEquiv A.val A.property).symm

theorem actualRowChosenFixedChart_center (A : Z) : actualRowChosenFixedChart A A = 0 := by
  change actualRowFixedChart (actualRowChooseChart A) A = 0
  rw [actualRowFixedChart_apply,actualRowAmbientChart_center]
  exact map_zero _

theorem actualRowChosenFixedChart_zero_target (A : Z) :
    (0 : M) ∈ (actualRowChosenFixedChart A).target :=
  actualRowChosenFixedChart_center A ▸
    (actualRowChosenFixedChart A).map_source (actualRowChooseChart_source A)

theorem actualRowChosenMatrixParameter_center (A : Z) : actualRowChosenMatrixParameter A 0 = A.val := by
  let C := actualRowChosenFixedChart A
  have h : C.symm 0 = A := by
    rw [← actualRowChosenFixedChart_center A]
    exact C.left_inv (actualRowChooseChart_source A)
  exact (actualRowFixedChart_symm_value (actualRowChooseChart A) 0
    (actualRowChosenFixedChart_zero_target A)).symm.trans (congrArg Subtype.val h)

theorem actualRowChosenMatrixParameter_smooth (A : Z) :
    ContDiffOn ℝ ∞ (actualRowChosenMatrixParameter A) (actualRowChosenFixedChart A).target := by
  let c := actualRowChooseChart A
  let L := (actualRowFixedModelEquiv A.val A.property).symm
  have hm : MapsTo L (actualRowChosenFixedChart A).target (rowSliceTarget c) := by
    intro x hx
    change x ∈ (actualRowFixedChart c).target at hx
    rwa [actualRowFixedChart_target] at hx
  exact (actualRowZeroSlice_ambient_smooth c).comp L.contDiff.contDiffOn hm

theorem actualRowChosenMatrixParameter_jet (A : Z) :
    HasFDerivAt (actualRowChosenMatrixParameter A) (actualRowInclusionDifferential A) 0 := by
  rw [actualRowInclusionDifferential_eq]
  exact actualRowFixedParameter_jet (actualRowChooseChart A)

/-- The new chart changes the true existing Gram parameter, not the
ambient matrix carrier or the topology. Its second coordinate is the
actual skew gauge, of the actual varying row frame. -/
def actualRowGaugeCoordinates (A : Z) (x : M) : ActualRowHorizontal A × N :=
  (actualRowHorizontalProjection A x,actualRowGauge A (actualRowChosenMatrixParameter A x))

theorem actualRowGaugeCoordinates_center (A : Z) : actualRowGaugeCoordinates A 0 = 0 := by
  change (actualRowHorizontalProjection A 0,actualRowGauge A (actualRowChosenMatrixParameter A 0)) = (0,0)
  rw [map_zero,actualRowChosenMatrixParameter_center,actualRowGauge_center]

theorem actualRowGaugeCoordinates_smooth (A : Z) :
    ContDiffOn ℝ ∞ (actualRowGaugeCoordinates A) (actualRowChosenFixedChart A).target :=
  (actualRowHorizontalProjection A).contDiff.contDiffOn.prodMk
    ((actualRowGauge A).contDiff.comp_contDiffOn (actualRowChosenMatrixParameter_smooth A))

theorem actualRowGaugeCoordinates_jet (A : Z) :
    HasFDerivAt (actualRowGaugeCoordinates A) (actualRowOrbitSplit A).toContinuousLinearMap 0 := by
  exact (actualRowHorizontalProjection A).hasFDerivAt.prodMk
    ((actualRowGauge A).hasFDerivAt.comp 0 (actualRowChosenMatrixParameter_jet A))

structure ActualRowGaugeCoordinateChart (A : Z) where
  chart : OpenPartialHomeomorph M (ActualRowHorizontal A × N)
  zero_source : (0 : M) ∈ chart.source
  source_inside : chart.source ⊆ (actualRowChosenFixedChart A).target
  formula : (chart : M → ActualRowHorizontal A × N) = actualRowGaugeCoordinates A
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : (ActualRowHorizontal A × N) → M) chart.target
  inverse_jet : HasFDerivAt (chart.symm : (ActualRowHorizontal A × N) → M)
    (actualRowOrbitSplit A).symm.toContinuousLinearMap 0

/-- Ordinary IFT applied to the actual coordinates and the explicit
linear split. Its inverse is C∞ on the entire restricted true target. -/
theorem actualRowGaugeCoordinateChart_nonempty (A : Z) :
    Nonempty (ActualRowGaugeCoordinateChart A) := by
  let T := ActualRowHorizontal A × N
  let C := actualRowChosenFixedChart A
  let f := actualRowGaugeCoordinates A
  let L := actualRowOrbitSplit A
  have hC : (0 : M) ∈ C.target := actualRowChosenFixedChart_zero_target A
  have hf : ContDiffOn ℝ ∞ f C.target := actualRowGaugeCoordinates_smooth A
  have h0 : f 0 = (0 : T) := actualRowGaugeCoordinates_center A
  have hd : HasFDerivAt f L.toContinuousLinearMap 0 := actualRowGaugeCoordinates_jet A
  have hAt : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (C.open_target.mem_nhds hC)
  let E := hAt.toOpenPartialHomeomorph f hd (by simp)
  have hE : (E : M → T) = f := rfl
  have hE0 : (0 : M) ∈ E.source := hAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  let I : Set (M →L[ℝ] T) := range ((↑) : (M ≃L[ℝ] T) → _)
  have hI : IsOpen I := ContinuousLinearEquiv.isOpen
  let U := C.target ∩ fderiv ℝ f ⁻¹' I
  have hU : IsOpen U :=
    (hf.continuousOn_fderiv_of_isOpen C.open_target (by simp)).isOpen_inter_preimage
      C.open_target hI
  let D := E.restrOpen U hU
  have hD : (D : M → T) = f := rfl
  have hD0 : (0 : M) ∈ D.source := ⟨hE0,hC,⟨L,hd.fderiv.symm⟩⟩
  have hD0' : D 0 = (0 : T) := h0
  have hz : (0 : T) ∈ D.target := hD0' ▸ D.map_source hD0
  have hi0 : D.symm (0 : T) = 0 :=
    (congrArg (D.symm : T → M) hD0'.symm).trans (D.left_inv hD0)
  have hi : ContDiffOn ℝ ∞ (D.symm : T → M) D.target := by
    intro x hx
    have hxU : D.symm x ∈ U := (D.map_target hx).2
    obtain ⟨K,hK⟩ := hxU.2
    have hxAt : ContDiffAt ℝ ∞ f (D.symm x) :=
      hf.contDiffAt (C.open_target.mem_nhds hxU.1)
    have hxD : HasFDerivAt f K.toContinuousLinearMap (D.symm x) := by
      rw [hK]
      exact (hxAt.differentiableAt (by simp)).hasFDerivAt
    have hxE : x ∈ E.target := hx.1
    exact (E.contDiffAt_symm (f₀' := K) hxE (by rwa [hE]) (by rwa [hE]) :
      ContDiffAt ℝ ∞ (E.symm : T → M) x).contDiffWithinAt
  have hdD : HasFDerivAt (D : M → T) L.toContinuousLinearMap (D.symm 0) := by
    rw [hi0,hD]
    exact hd
  exact ⟨⟨D,hD0,fun _ hx ↦ hx.2.1,hD,hi,D.hasFDerivAt_symm (f' := L) hz hdD⟩⟩

/-- Actual physical chart on an open part of the original row level. -/
def actualRowGaugeChart (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    OpenPartialHomeomorph Z (ActualRowHorizontal A × N) :=
  (actualRowChosenFixedChart A).trans d.chart

theorem actualRowGaugeChart_center_source (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    A ∈ (actualRowGaugeChart A d).source := by
  change A ∈ (actualRowChosenFixedChart A).source ∩
    (actualRowChosenFixedChart A) ⁻¹' d.chart.source
  refine ⟨actualRowChooseChart_source A,?_⟩
  change actualRowChosenFixedChart A A ∈ d.chart.source
  rw [actualRowChosenFixedChart_center]
  exact d.zero_source

theorem actualRowGaugeChart_center (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    actualRowGaugeChart A d A = 0 := by
  change d.chart (actualRowChosenFixedChart A A) = 0
  rw [actualRowChosenFixedChart_center,d.formula,actualRowGaugeCoordinates_center]

theorem actualRowGaugeChart_second (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (B : Z) (hB : B ∈ (actualRowGaugeChart A d).source) :
    (actualRowGaugeChart A d B).2 = actualRowGauge A B.val := by
  let C := actualRowChosenFixedChart A
  have hx : B ∈ C.source := hB.1
  have ht : C B ∈ C.target := C.map_source hx
  have hd := actualRowFixedChart_symm_value (actualRowChooseChart A) (C B) ht
  have hx' : actualRowChosenMatrixParameter A (C B) = B.val :=
    hd.symm.trans (congrArg Subtype.val (C.left_inv hx))
  change (d.chart (C B)).2 = actualRowGauge A B.val
  rw [d.formula]
  exact congrArg (actualRowGauge A) hx'

/-- The true local geometric slice is the zero section of this chart,
equivalently the original cross Gram matrix BAᴴ is Hermitian. -/
theorem actualRowGaugeChart_zero_iff (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (B : Z) (hB : B ∈ (actualRowGaugeChart A d).source) :
    (actualRowGaugeChart A d B).2 = 0 ↔ (B.val * A.valᴴ)ᴴ = B.val * A.valᴴ := by
  rw [actualRowGaugeChart_second A d B hB,actualRowGauge_zero_iff]


theorem actualRowGaugeChart_target (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    (actualRowGaugeChart A d).target = d.chart.target := by
  ext y
  change y ∈ d.chart.target ∧ d.chart.symm y ∈ (actualRowChosenFixedChart A).target ↔
    y ∈ d.chart.target
  exact ⟨And.left,fun hy ↦ ⟨hy,d.source_inside (d.chart.map_target hy)⟩⟩

theorem actualRowGaugeChart_inverse_matrix_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    ContDiffOn ℝ ∞ (fun y ↦ ((actualRowGaugeChart A d).symm y).val)
      (actualRowGaugeChart A d).target := by
  rw [actualRowGaugeChart_target]
  have h := (actualRowChosenMatrixParameter_smooth A).comp d.inverse_smooth
    (fun y hy ↦ d.source_inside (d.chart.map_target hy))
  apply h.congr
  intro y hy
  exact actualRowFixedChart_symm_value (actualRowChooseChart A) (d.chart.symm y)
    (d.source_inside (d.chart.map_target hy))

def actualRowGaugeSliceDomain (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    Set (ActualRowHorizontal A) :=
  (fun h ↦ (h,(0 : N))) ⁻¹' (actualRowGaugeChart A d).target

def actualRowGaugeSliceParameter (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (x : ActualRowHorizontal A) : Z := (actualRowGaugeChart A d).symm (x,0)

theorem actualRowGaugeSliceDomain_open (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    IsOpen (actualRowGaugeSliceDomain A d) :=
  (actualRowGaugeChart A d).open_target.preimage (continuous_id.prodMk continuous_const)

theorem actualRowGaugeSliceDomain_zero (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    0 ∈ actualRowGaugeSliceDomain A d := by
  change (0 : ActualRowHorizontal A × N) ∈ (actualRowGaugeChart A d).target
  rw [← actualRowGaugeChart_center A d]
  exact (actualRowGaugeChart A d).map_source (actualRowGaugeChart_center_source A d)

theorem actualRowGaugeSliceParameter_range (A : Z) (d : ActualRowGaugeCoordinateChart A) (B : Z) :
    (∃ x ∈ actualRowGaugeSliceDomain A d, actualRowGaugeSliceParameter A d x = B) ↔
      B ∈ (actualRowGaugeChart A d).source ∧ (B.val * A.valᴴ)ᴴ = B.val * A.valᴴ := by
  let C := actualRowGaugeChart A d
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h : (x,(0 : N)) ∈ C.target := hx
    have h' : C.symm (x,0) ∈ C.source := C.map_target h
    refine ⟨h', (actualRowGaugeChart_zero_iff A d (C.symm (x,0)) h').mp ?_⟩
    rw [C.right_inv h]
  · rintro ⟨h,hh⟩
    have hz : (C B).2 = 0 := (actualRowGaugeChart_zero_iff A d B h).mpr hh
    have hC : ((C B).1,(0 : N)) = C B := Prod.ext rfl hz.symm
    refine ⟨(C B).1,?_ ,?_⟩
    · change ((C B).1,(0 : N)) ∈ C.target
      rw [hC]
      exact C.map_source h
    · change C.symm ((C B).1,0) = B
      rw [hC,C.left_inv h]

/-- Actual parametrization of the local gauge slice in the original
matrix coordinates is smooth on its true open horizontal domain. -/
theorem actualRowGaugeSliceParameter_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    ContDiffOn ℝ ∞ (fun x ↦ (actualRowGaugeSliceParameter A d x).val)
      (actualRowGaugeSliceDomain A d) :=
  (actualRowGaugeChart_inverse_matrix_smooth A d).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ hx)

/-- The true derivative of this particular physical slice parameter at
its original center is exactly the verified horizontal tangent inclusion. -/
theorem actualRowGaugeSliceParameter_jet (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    HasFDerivAt (fun x ↦ (actualRowGaugeSliceParameter A d x).val)
      ((actualRowInclusionDifferential A).comp (actualRowOrbitRetraction A).ker.subtypeL) 0 := by
  let E := actualRowOrbitSplit A
  let C := actualRowGaugeChart A d
  let j := ContinuousLinearMap.inl ℝ (ActualRowHorizontal A) N
  have hE0 : d.chart 0 = 0 := by rw [d.formula,actualRowGaugeCoordinates_center]
  have h00 : d.chart.symm 0 = 0 := by
    rw [← hE0,d.chart.left_inv d.zero_source]
  have hp : HasFDerivAt (actualRowChosenMatrixParameter A) (actualRowInclusionDifferential A)
      (d.chart.symm 0) := by
    rw [h00]
    exact actualRowChosenMatrixParameter_jet A
  have hL : E.symm.toContinuousLinearMap.comp j = (actualRowOrbitRetraction A).ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change E.symm (x,(0 : N)) = x.val
    rw [show E = actualRowOrbitSplit A from rfl,actualRowOrbitSplit_symm_apply,map_zero,add_zero]
  have hJ₀ : HasFDerivAt (d.chart.symm : (ActualRowHorizontal A × N) → M)
      E.symm.toContinuousLinearMap (j 0) := by
    rw [map_zero]
    exact d.inverse_jet
  have hJ : HasFDerivAt (fun x : ActualRowHorizontal A ↦ d.chart.symm (x,0))
      (E.symm.toContinuousLinearMap.comp j) 0 :=
    hJ₀.comp (f := fun x : ActualRowHorizontal A ↦ j x) (0 : ActualRowHorizontal A) j.hasFDerivAt
  have h := hp.comp (f := fun x : ActualRowHorizontal A ↦ d.chart.symm (x,0))
    (0 : ActualRowHorizontal A) hJ
  rw [hL] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(actualRowGaugeSliceDomain_open A d).mem_nhds (actualRowGaugeSliceDomain_zero A d)]
    with x hx
  have hx' : (x,(0 : N)) ∈ d.chart.target := by
    have hxC : (x,(0 : N)) ∈ C.target := hx
    rwa [actualRowGaugeChart_target] at hxC
  exact actualRowFixedChart_symm_value (actualRowChooseChart A) (d.chart.symm (x,0))
    (d.source_inside (d.chart.map_target hx'))

#print axioms actualRowChosenMatrixParameter_jet
#print axioms actualRowGaugeCoordinates_jet
#print axioms actualRowGaugeCoordinateChart_nonempty
#print axioms actualRowGaugeChart_center_source
#print axioms actualRowGaugeChart_second
#print axioms actualRowGaugeChart_zero_iff
#print axioms actualRowGaugeSliceParameter_range
#print axioms actualRowGaugeSliceParameter_smooth
#print axioms actualRowGaugeSliceParameter_jet
end CannasHarness.Smooth.HW20ActualRowGaugeSlice
