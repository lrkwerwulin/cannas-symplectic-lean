import CannasHarness.HW20ActualRowGrassmannGraphChartJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A local inverse for the literal HW20(1) graph readout in the
pre-existing stock quotient coordinates. The source is restricted to
the true graph domain and invertible-derivative locus. Nothing is
claimed about arbitrary graph parameters beyond the IFT neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphJet
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChartJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IW" => (𝓘(ℝ,W))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- Full intersection of the existing chart coordinates with the
preimage of the literal graph open in the original orbit quotient. -/
def actualRowGraphChartDomain (w : ActualRowSaturatedSliceWindow A d e) : Set W :=
  (actualRowQuotientFixedChart w).target ∩
    (actualRowQuotientFixedChart w).symm ⁻¹' actualRowGraphOrbitWindow A

theorem actualRowGraphChartDomain_open (w : ActualRowSaturatedSliceWindow A d e) :
    IsOpen (actualRowGraphChartDomain w) := by
  let C := actualRowQuotientFixedChart w
  exact C.symm.continuousOn.isOpen_inter_preimage C.open_target (actualRowGraphOrbitWindow_open A)

theorem actualRowGraphChart_center (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowOrbitProject A ∈ (actualRowQuotientFixedChart w).source ∧
      actualRowQuotientFixedChart w (actualRowOrbitProject A) = 0 := by
  have hA := actualRowSaturatedSliceNeighborhood_center A d e w
  have hRead : actualRowSaturationReadout w A = 0 := by
    apply actualRowSaturationReadout_eq w A hA 0 w.zero_horizontal 1
    rw [actualRowGaugeSliceParameter_center,CannasHarness.Smooth.HW20ActualUnitaryOrbitJet.actualUnitaryOrbit_one]
  exact ⟨actualRowQuotientProject_mem_source w A hA,by
    rw [actualRowQuotientProject_chart_readout w A hA,hRead,map_zero]⟩

theorem actualRowGraphChartDomain_center (w : ActualRowSaturatedSliceWindow A d e) :
    (0 : W) ∈ actualRowGraphChartDomain w := by
  let C := actualRowQuotientFixedChart w
  obtain ⟨hA,h0⟩ := actualRowGraphChart_center w
  have hq : C.symm 0 = actualRowOrbitProject A := by
    change C (actualRowOrbitProject A) = 0 at h0
    rw [← h0,C.left_inv hA]
  refine ⟨h0 ▸ C.map_source hA,?_⟩
  change C.symm 0 ∈ actualRowGraphOrbitWindow A
  rw [hq]
  exact ⟨A,actualRowGraphWindow_center A,rfl⟩

private def physicalSection (_w : ActualRowSaturatedSliceWindow A d e) : W → Z :=
  actualRowGaugeSliceParameter A d ∘ (actualNativeRowHorizontalEquiv A).symm

private theorem physicalSection_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffOn IW IM ∞ (physicalSection w) (actualRowQuotientFixedChart w).target :=
  (actualRowSaturatedSliceSection_smooth w).comp
    (actualNativeRowHorizontalEquiv A).symm.contDiff.contMDiff.contMDiffOn
    (fun x hx ↦ (Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx)

private theorem physicalSection_mem (w : ActualRowSaturatedSliceWindow A d e) {x : W}
    (hx : x ∈ actualRowGraphChartDomain w) :
    physicalSection w x ∈ actualRowGraphWindow A := by
  have hp := actualRowQuotientFixedChart_symm_project w x
    ((Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx.1)
  have hq : (actualRowQuotientFixedChart w).symm x ∈ actualRowGraphOrbitWindow A := hx.2
  change (actualRowQuotientFixedChart w).symm x = actualRowOrbitProject (physicalSection w x) at hp
  rw [hp] at hq
  change physicalSection w x ∈ actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow A at hq
  rwa [actualRowGraphOrbitWindow_preimage] at hq

theorem actualRowGraphChart_eq_orbit (w : ActualRowSaturatedSliceWindow A d e) {x : W}
    (hx : x ∈ actualRowGraphChartDomain w) :
    actualRowGraphInQuotientChart w x =
      actualRowGraphOrbitParameter A ⟨(actualRowQuotientFixedChart w).symm x,hx.2⟩ := by
  classical
  have hq : (actualRowQuotientFixedChart w).symm x ∈ actualRowGraphOrbitWindow A := hx.2
  unfold actualRowGraphInQuotientChart
  exact dif_pos hq

theorem actualRowGraphChart_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContDiffOn ℝ ∞ (actualRowGraphInQuotientChart w) (actualRowGraphChartDomain w) := by
  let C := actualRowQuotientFixedChart w
  rw [← contMDiffOn_iff_contDiffOn]
  have hp : ContMDiffOn IW IM ∞ (physicalSection w) (actualRowGraphChartDomain w) :=
    (physicalSection_smooth w).mono fun _ hx ↦ hx.1
  have hg : ContMDiffOn IM IW ∞ (actualRowGraphParameter A) (actualRowGraphWindow A) :=
    fun p hp ↦ (actualRowGraphParameter_native_smoothAt A p hp).contMDiffWithinAt
  refine (hg.comp hp (fun _ hx ↦ physicalSection_mem w hx)).congr ?_
  intro x hx
  have hq : C.symm x = actualRowOrbitProject (physicalSection w x) :=
    actualRowQuotientFixedChart_symm_project w x
      ((Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx.1)
  have he := actualRowGraphChart_eq_orbit w hx
  change actualRowGraphInQuotientChart w x = actualRowGraphOrbitParameter A ⟨C.symm x,hx.2⟩ at he
  rw [he]
  have hsub : (⟨C.symm x,hx.2⟩ : ↥(actualRowGraphOrbitWindow A)) =
      ⟨actualRowOrbitProject (physicalSection w x),⟨physicalSection w x,physicalSection_mem w hx,rfl⟩⟩ :=
    Subtype.ext hq
  rw [hsub]
  exact actualRowGraphOrbitParameter_class A (physicalSection w x) (physicalSection_mem w hx)

theorem actualRowGraphChart_zero (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowGraphInQuotientChart w 0 = 0 := by
  let C := actualRowQuotientFixedChart w
  obtain ⟨hA,h0⟩ := actualRowGraphChart_center w
  have hq : C.symm 0 = actualRowOrbitProject A := by
    change C (actualRowOrbitProject A) = 0 at h0
    rw [← h0,C.left_inv hA]
  let hx := actualRowGraphChartDomain_center w
  rw [actualRowGraphChart_eq_orbit w hx]
  have he : (⟨C.symm 0,hx.2⟩ : ↥(actualRowGraphOrbitWindow A)) =
      ⟨actualRowOrbitProject A,⟨A,actualRowGraphWindow_center A,rfl⟩⟩ := Subtype.ext hq
  change actualRowGraphOrbitParameter A ⟨C.symm 0,hx.2⟩ = 0
  rw [he]
  exact (actualRowGraphOrbitParameter_class A A (actualRowGraphWindow_center A)).trans
    (actualRowGraphParameter_center A)

structure ActualRowGraphCoordinateInverse (w : ActualRowSaturatedSliceWindow A d e) where
  chart : OpenPartialHomeomorph W W
  zero_source : 0 ∈ chart.source
  source_inside : chart.source ⊆ actualRowGraphChartDomain w
  formula : (chart : W → W) = actualRowGraphInQuotientChart w
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : W → W) chart.target

/-- IFT on the original chart's true determinant domain, shrinking so
the inverse is C∞ throughout its actual open target. -/
theorem actualRowGraphCoordinateInverse_nonempty (w : ActualRowSaturatedSliceWindow A d e) :
    Nonempty (ActualRowGraphCoordinateInverse w) := by
  let f := actualRowGraphInQuotientChart w
  let s := actualRowGraphChartDomain w
  let L := ContinuousLinearEquiv.refl ℝ W
  have hs : IsOpen s := actualRowGraphChartDomain_open w
  have h0 : (0 : W) ∈ s := actualRowGraphChartDomain_center w
  have hf : ContDiffOn ℝ ∞ f s := actualRowGraphChart_smooth w
  have hd : HasFDerivAt f L.toContinuousLinearMap 0 := actualRowGraphInQuotientChart_jet w
  have hAt : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (hs.mem_nhds h0)
  let E := hAt.toOpenPartialHomeomorph f hd (by simp)
  have hE : (E : W → W) = f := rfl
  have hE0 : (0 : W) ∈ E.source := hAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  let I : Set (W →L[ℝ] W) := range ((↑) : (W ≃L[ℝ] W) → _)
  have hI : IsOpen I := ContinuousLinearEquiv.isOpen
  let U := s ∩ fderiv ℝ f ⁻¹' I
  have hU : IsOpen U := (hf.continuousOn_fderiv_of_isOpen hs (by simp)).isOpen_inter_preimage hs hI
  let D := E.restrOpen U hU
  have hD0 : (0 : W) ∈ D.source := ⟨hE0,h0,⟨L,hd.fderiv.symm⟩⟩
  have hi : ContDiffOn ℝ ∞ (D.symm : W → W) D.target := by
    intro x hx
    have hxU : D.symm x ∈ U := (D.map_target hx).2
    obtain ⟨K,hK⟩ := hxU.2
    have hxAt : ContDiffAt ℝ ∞ f (D.symm x) := hf.contDiffAt (hs.mem_nhds hxU.1)
    have hxD : HasFDerivAt f K.toContinuousLinearMap (D.symm x) := by
      rw [hK]
      exact (hxAt.differentiableAt (by simp)).hasFDerivAt
    have hxE : x ∈ E.target := hx.1
    exact (E.contDiffAt_symm (f₀' := K) hxE (by rwa [hE]) (by rwa [hE]) :
      ContDiffAt ℝ ∞ (E.symm : W → W) x).contDiffWithinAt
  exact ⟨⟨D,hD0,fun _ hx ↦ hx.2.1,rfl,hi⟩⟩

#print axioms actualRowGraphChartDomain_open
#print axioms actualRowGraphChart_center
#print axioms actualRowGraphChartDomain_center
#print axioms actualRowGraphChart_eq_orbit
#print axioms actualRowGraphChart_smooth
#print axioms actualRowGraphChart_zero
#print axioms actualRowGraphCoordinateInverse_nonempty
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
