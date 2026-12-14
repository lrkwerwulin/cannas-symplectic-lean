import CannasHarness.HW20ActualRowActionSliceJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The actual local unitary action times the actual transverse slice
is a diffeomorphism in the literal original row charts near (0,0).
Its source includes only the true unitary/slice parameter windows.
This does not identify any distinct points globally or assert quotient
manifold data. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Function Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowActionSliceProduct

open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "IM" => (𝓘(ℝ,M))

/-- True parameter window and true ambient constraint that the product
lies in the source of the native row chart at the center. -/
def actualRowActionSliceAdmissible (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    Set (ActualRowHorizontal A × N) :=
  actualRowActionSliceDomain A d ∩
    actualRowActionSliceMatrix A d ⁻¹' (actualRowChooseChart A).chart.source

theorem actualRowActionSliceAdmissible_open (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    IsOpen (actualRowActionSliceAdmissible A d) :=
  (actualRowActionSliceMatrix_smooth A d).continuousOn.isOpen_inter_preimage
    (actualRowActionSliceDomain_open A d) (actualRowChooseChart A).chart.open_source

theorem actualRowActionSliceAdmissible_zero (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    0 ∈ actualRowActionSliceAdmissible A d := by
  refine ⟨actualRowActionSliceDomain_zero A d,?_⟩
  change actualRowActionSliceMatrix A d 0 ∈ (actualRowChooseChart A).chart.source
  rw [actualRowActionSliceMatrix_center]
  exact (actualRowChooseChart A).center_source

theorem actualRowActionSlice_in_row_chart (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) (hp : p ∈ actualRowActionSliceAdmissible A d) :
    actualRowActionSlice A d p ∈ (actualRowChosenFixedChart A).source := by
  change actualRowActionSlice A d p ∈ (actualRowFixedChart (actualRowChooseChart A)).source
  rw [actualRowFixedChart_source]
  change (actualRowActionSlice A d p).val ∈ (actualRowChooseChart A).chart.source
  rw [actualRowActionSliceMatrix_val A d p hp.1]
  exact hp.2

structure ActualRowActionSliceCoordinateChart (A : Z) (d : ActualRowGaugeCoordinateChart A) where
  chart : OpenPartialHomeomorph (ActualRowHorizontal A × N) M
  zero_source : 0 ∈ chart.source
  source_inside : chart.source ⊆ actualRowActionSliceAdmissible A d
  formula : (chart : (ActualRowHorizontal A × N) → M) = actualRowActionSliceCoordinates A d
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : M → (ActualRowHorizontal A × N)) chart.target
  inverse_jet : HasFDerivAt (chart.symm : M → (ActualRowHorizontal A × N))
    (actualRowOrbitSplit A).toContinuousLinearMap 0

/-- Actual product IFT on the genuine admissible original chart domain.
The inverse on the full restricted chart target is C∞. -/
theorem actualRowActionSliceCoordinateChart_nonempty (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    Nonempty (ActualRowActionSliceCoordinateChart A d) := by
  let T := ActualRowHorizontal A × N
  let f := actualRowActionSliceCoordinates A d
  let L := (actualRowOrbitSplit A).symm
  let s := actualRowActionSliceAdmissible A d
  have hs : IsOpen s := actualRowActionSliceAdmissible_open A d
  have hs0 : (0 : T) ∈ s := actualRowActionSliceAdmissible_zero A d
  have hf : ContDiffOn ℝ ∞ f s := (actualRowActionSliceCoordinates_smooth A d).mono fun _ hp ↦ hp.1
  have h0 : f 0 = (0 : M) := actualRowActionSliceCoordinates_center A d
  have hd : HasFDerivAt f L.toContinuousLinearMap 0 := actualRowActionSliceCoordinates_jet A d
  have hAt : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (hs.mem_nhds hs0)
  let E := hAt.toOpenPartialHomeomorph f hd (by simp)
  have hE : (E : T → M) = f := rfl
  have hE0 : (0 : T) ∈ E.source := hAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  let I : Set (T →L[ℝ] M) := range ((↑) : (T ≃L[ℝ] M) → _)
  have hI : IsOpen I := ContinuousLinearEquiv.isOpen
  let U := s ∩ fderiv ℝ f ⁻¹' I
  have hU : IsOpen U := (hf.continuousOn_fderiv_of_isOpen hs (by simp)).isOpen_inter_preimage hs hI
  let D := E.restrOpen U hU
  have hD : (D : T → M) = f := rfl
  have hD0 : (0 : T) ∈ D.source := ⟨hE0,hs0,⟨L,hd.fderiv.symm⟩⟩
  have hD0' : D 0 = (0 : M) := h0
  have hz : (0 : M) ∈ D.target := hD0' ▸ D.map_source hD0
  have hi0 : D.symm (0 : M) = 0 :=
    (congrArg (D.symm : M → T) hD0'.symm).trans (D.left_inv hD0)
  have hi : ContDiffOn ℝ ∞ (D.symm : M → T) D.target := by
    intro x hx
    have hxU : D.symm x ∈ U := (D.map_target hx).2
    obtain ⟨K,hK⟩ := hxU.2
    have hxAt : ContDiffAt ℝ ∞ f (D.symm x) := hf.contDiffAt (hs.mem_nhds hxU.1)
    have hxD : HasFDerivAt f K.toContinuousLinearMap (D.symm x) := by
      rw [hK]
      exact (hxAt.differentiableAt (by simp)).hasFDerivAt
    have hxE : x ∈ E.target := hx.1
    exact (E.contDiffAt_symm (f₀' := K) hxE (by rwa [hE]) (by rwa [hE]) :
      ContDiffAt ℝ ∞ (E.symm : M → T) x).contDiffWithinAt
  have hdD : HasFDerivAt (D : T → M) L.toContinuousLinearMap (D.symm 0) := by
    rw [hi0,hD]
    exact hd
  exact ⟨⟨D,hD0,fun _ hx ↦ hx.2.1,hD,hi,D.hasFDerivAt_symm (f' := L) hz hdD⟩⟩

/-- Composition with the original native row chart, hence a genuine
open partial homeomorphism for the preexisting row topology. -/
def actualRowActionSliceProduct (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    OpenPartialHomeomorph (ActualRowHorizontal A × N) Z :=
  e.chart.trans (actualRowChosenFixedChart A).symm

theorem actualRowActionSliceProduct_source (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    (actualRowActionSliceProduct A d e).source = e.chart.source := by
  ext p
  change p ∈ e.chart.source ∧ e.chart p ∈ (actualRowChosenFixedChart A).target ↔ p ∈ e.chart.source
  refine ⟨And.left,fun hp ↦ ⟨hp,?_⟩⟩
  have ht := (actualRowChosenFixedChart A).map_source (actualRowActionSlice_in_row_chart A d p
    (e.source_inside hp))
  rw [e.formula,actualRowActionSliceCoordinates_formula A d p (e.source_inside hp).1]
  exact ht

theorem actualRowActionSliceProduct_apply (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (p : ActualRowHorizontal A × N)
    (hp : p ∈ (actualRowActionSliceProduct A d e).source) :
    actualRowActionSliceProduct A d e p = actualRowActionSlice A d p := by
  rw [actualRowActionSliceProduct_source] at hp
  change (actualRowChosenFixedChart A).symm (e.chart p) = actualRowActionSlice A d p
  rw [e.formula,actualRowActionSliceCoordinates_formula A d p (e.source_inside hp).1]
  exact (actualRowChosenFixedChart A).left_inv
    (actualRowActionSlice_in_row_chart A d p (e.source_inside hp))

theorem actualRowActionSliceProduct_center (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    0 ∈ (actualRowActionSliceProduct A d e).source ∧
      actualRowActionSliceProduct A d e 0 = A ∧ A ∈ (actualRowActionSliceProduct A d e).target := by
  let C := actualRowActionSliceProduct A d e
  have hz : 0 ∈ C.source := by
    rw [actualRowActionSliceProduct_source]
    exact e.zero_source
  have hC : C 0 = A :=
    (actualRowActionSliceProduct_apply A d e 0 hz).trans (actualRowActionSlice_center A d)
  have ht : A ∈ C.target := by simpa only [hC] using C.map_source hz
  exact ⟨hz,hC,ht⟩

local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

theorem actualRowActionSliceProduct_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    ContMDiffOn 𝓘(ℝ,ActualRowHorizontal A × N) IM ∞ (actualRowActionSliceProduct A d e)
      (actualRowActionSliceProduct A d e).source := by
  letI := actualRowLevel_isManifold ι κ
  let C := actualRowChosenFixedChart A
  have hC : C ∈ maximalAtlas IM ∞ Z := by change chartAt M A ∈ _; exact chart_mem_maximalAtlas A
  have he : ContDiffOn ℝ ∞ (e.chart : (ActualRowHorizontal A × N) → M)
      (actualRowActionSliceProduct A d e).source := by
    rw [e.formula]
    exact (actualRowActionSliceCoordinates_smooth A d).mono fun p hp ↦ (e.source_inside hp.1).1
  exact (contMDiffOn_symm_of_mem_maximalAtlas hC).comp he.contMDiffOn fun _ hp ↦ hp.2

theorem actualRowActionSliceProduct_inverse_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    ContMDiffOn IM 𝓘(ℝ,ActualRowHorizontal A × N) ∞ (actualRowActionSliceProduct A d e).symm
      (actualRowActionSliceProduct A d e).target := by
  letI := actualRowLevel_isManifold ι κ
  let C := actualRowChosenFixedChart A
  have hC : C ∈ maximalAtlas IM ∞ Z := by change chartAt M A ∈ _; exact chart_mem_maximalAtlas A
  exact e.inverse_smooth.contMDiffOn.comp
    ((contMDiffOn_of_mem_maximalAtlas hC).mono fun _ hp ↦ hp.1) fun _ hp ↦ hp.2

#print axioms actualRowActionSlice_in_row_chart
#print axioms actualRowActionSliceCoordinateChart_nonempty
#print axioms actualRowActionSliceProduct_source
#print axioms actualRowActionSliceProduct_apply
#print axioms actualRowActionSliceProduct_center
#print axioms actualRowActionSliceProduct_smooth
#print axioms actualRowActionSliceProduct_inverse_smooth
end CannasHarness.Smooth.HW20ActualRowActionSliceProduct
