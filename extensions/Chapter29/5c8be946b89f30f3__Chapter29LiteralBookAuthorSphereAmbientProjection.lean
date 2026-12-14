import CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Filter Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea

local notation "IW" => 𝓘(ℝ,C2)
local notation "I₂" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

def bookProjectionDen (south : Bool) : Fin 2 := if south then 1 else 0
def bookProjectionNum (south : Bool) : Fin 2 := if south then 0 else 1
def bookProjectionRatio (south : Bool) : C2 → ℂ :=
  bookAuthorRatio (bookProjectionDen south) (bookProjectionNum south)

theorem bookProjectionDen_ne_num (south : Bool) : bookProjectionDen south ≠ bookProjectionNum south := by
  cases south <;> decide

def bookProjectionWindow (south : Bool) : Set C2 := {w | w (bookProjectionDen south) ≠ 0}

theorem bookProjectionWindow_open (south : Bool) : IsOpen (bookProjectionWindow south) :=
  isOpen_ne_fun (bookAuthorSlot (bookProjectionDen south)).continuous continuous_const

theorem bookProjectionWindow_cover (w : C2) (hw : w ≠ 0) :
    w ∈ bookProjectionWindow false ∨ w ∈ bookProjectionWindow true := by
  change w 0 ≠ 0 ∨ w 1 ≠ 0
  by_cases h : w 0 = 0
  · right
    intro hh
    apply hw
    funext i
    fin_cases i
    · exact h
    · exact hh
  · exact Or.inl h

theorem bookOriginalLevel_nonzero (w : BookAuthorIntervalLevel) : w.val ≠ 0 := by
  intro h
  have he := bookAuthorLevel_energy w
  rw [h] at he
  norm_num at he

private theorem opposite_ratio_inverse_same_point (w : C2) (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) :
    bookNorthSphereChart.symm (w 1 / w 0) = bookSouthSphereChart.symm (w 0 / w 1) := by
  let z := w 1/w 0
  have hz : z ≠ 0 := div_ne_zero h1 h0
  have hp := (bookNorthSphereInverse_mem_south z).mpr hz
  have he := bookSphereNorthToSouth_inv z hz
  rw [show z⁻¹ = w 0/w 1 from inv_div _ _] at he
  exact ((bookSouthSphereChart.left_inv hp).symm.trans (congrArg bookSouthSphereChart.symm he))

/-- The actual physical author quotient extended to ALL of the
original punctured ambient plane pair. Its value at zero is not used. -/
def bookAuthorSphereAmbientProjection (w : C2) : BookRoundSphere :=
  if w 0 ≠ 0 then bookNorthSphereChart.symm (bookProjectionRatio false w)
  else bookSouthSphereChart.symm (bookProjectionRatio true w)

/-- Either actual nonzero-slot neighborhood gives the SAME sphere
point, including in the overlap and at the other chart's pole. -/
theorem bookAuthorSphereAmbientProjection_in_window (i : Bool) (w : C2) (hw : w ∈ bookProjectionWindow i) :
    bookAuthorSphereAmbientProjection w = (bookSphereTwoCharts i).symm (bookProjectionRatio i w) := by
  cases i
  · change w 0 ≠ 0 at hw
    exact if_pos hw
  · change w 1 ≠ 0 at hw
    by_cases h0 : w 0 ≠ 0
    · rw [bookAuthorSphereAmbientProjection,if_pos h0]
      exact opposite_ratio_inverse_same_point w h0 hw
    · exact if_neg h0

theorem bookAuthorSphereAmbientProjection_in_chart (i : Bool) (w : C2) (hw : w ∈ bookProjectionWindow i) :
    bookAuthorSphereAmbientProjection w ∈ (bookSphereTwoCharts i).source ∧
      bookSphereTwoCharts i (bookAuthorSphereAmbientProjection w) = bookProjectionRatio i w := by
  rw [bookAuthorSphereAmbientProjection_in_window i w hw]
  have hh : bookProjectionRatio i w ∈ (bookSphereTwoCharts i).target := by
    rw [bookSphereTwoCharts_target]
    exact mem_univ _
  exact ⟨(bookSphereTwoCharts i).map_target hh,(bookSphereTwoCharts i).right_inv hh⟩

/-- This is H applied to the literal original w-level projection,
not a second projectivization atlas. -/
theorem bookAuthorSphereAmbientProjection_on_original (w : BookAuthorIntervalLevel) :
    bookAuthorSphereAmbientProjection w.val =
      bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) := by
  have hcover := bookProjectionWindow_cover w.val (bookOriginalLevel_nonzero w)
  rcases hcover with h|h
  · rw [bookAuthorSphereAmbientProjection_in_window false w.val h]
    have hp : bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) ∈ bookNorthSphereChart.source :=
      (bookAuthorSphereNorthChart_source_original w).mpr h
    have hz : bookNorthSphereChart (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
        bookProjectionRatio false w.val :=
      bookAuthorSphereNorthChart_ratio w h
    exact (congrArg bookNorthSphereChart.symm hz).symm.trans (bookNorthSphereChart.left_inv hp)
  · rw [bookAuthorSphereAmbientProjection_in_window true w.val h]
    have hp : bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) ∈ bookSouthSphereChart.source :=
      (bookAuthorSphereSouthChart_source_original w).mpr h
    have hz : bookSouthSphereChart (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
        bookProjectionRatio true w.val :=
      bookAuthorSphereSouthChart_ratio w h
    exact (congrArg bookSouthSphereChart.symm hz).symm.trans (bookSouthSphereChart.left_inv hp)

theorem bookAuthorSphereAmbientProjection_contMDiffAt (w : C2) (hw : w ≠ 0) :
    ContMDiffAt IW I₂ ∞ bookAuthorSphereAmbientProjection w := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, w ∈ bookProjectionWindow i := by
    rcases bookProjectionWindow_cover w hw with hn|hs
    · exact ⟨false,hn⟩
    · exact ⟨true,hs⟩
  let e := bookSphereTwoCharts i
  have hr : ContDiffAt ℝ ∞ (bookProjectionRatio i) w := by
    have hu := ((bookAuthorSlot (bookProjectionNum i)).contDiff (n := ∞)).contDiffAt (x := w)
    have hv := ((bookAuthorSlot (bookProjectionDen i)).contDiff (n := ∞)).contDiffAt (x := w)
    have hv0 : bookAuthorSlot (bookProjectionDen i) w ≠ 0 := hi
    have hfun : bookProjectionRatio i =
        fun z : C2 => z (bookProjectionNum i) * (z (bookProjectionDen i))⁻¹ :=
      funext (fun z => div_eq_mul_inv (z (bookProjectionNum i)) (z (bookProjectionDen i)))
    rw [hfun]
    exact hu.mul (hv.inv hv0)
  have he : ContMDiffAt I₂ I₂ ∞ e.symm (bookProjectionRatio i w) := by
    have ht : bookProjectionRatio i w ∈ e.target := by
      rw [show e.target = univ from bookSphereTwoCharts_target i]
      exact mem_univ _
    exact contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I₂) (n := ∞) (bookSphereTwoCharts_mem_atlas i)) ht
  apply (he.comp w hr.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(bookProjectionWindow_open i).mem_nhds hi] with z hz
  exact bookAuthorSphereAmbientProjection_in_window i z hz

theorem bookAuthorSphereAmbientProjection_contMDiffOn :
    ContMDiffOn IW I₂ ∞ bookAuthorSphereAmbientProjection {w : C2 | w ≠ 0} :=
  fun w hw => (bookAuthorSphereAmbientProjection_contMDiffAt w hw).contMDiffWithinAt

/-- In the literal chart, nonzero complex scaling does not change the
ambient extension; this includes the actual diagonal phase quotient. -/
theorem bookAuthorSphereAmbientProjection_complex_scale (w : C2) (hw : w ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    bookAuthorSphereAmbientProjection (c • w) = bookAuthorSphereAmbientProjection w := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, w ∈ bookProjectionWindow i := by
    rcases bookProjectionWindow_cover w hw with hn|hs
    · exact ⟨false,hn⟩
    · exact ⟨true,hs⟩
  have hh : c • w ∈ bookProjectionWindow i := by
    change (c*w (bookProjectionDen i)) ≠ 0
    exact mul_ne_zero hc hi
  rw [bookAuthorSphereAmbientProjection_in_window i (c • w) hh,
    bookAuthorSphereAmbientProjection_in_window i w hi]
  apply congrArg (bookSphereTwoCharts i).symm
  change (c*w (bookProjectionNum i))/(c*w (bookProjectionDen i)) =
    w (bookProjectionNum i)/w (bookProjectionDen i)
  exact mul_div_mul_left _ _ hc

#print axioms bookProjectionWindow_open
#print axioms bookProjectionWindow_cover
#print axioms bookOriginalLevel_nonzero
#print axioms bookAuthorSphereAmbientProjection_in_window
#print axioms bookAuthorSphereAmbientProjection_in_chart
#print axioms bookAuthorSphereAmbientProjection_on_original
#print axioms bookAuthorSphereAmbientProjection_contMDiffOn
#print axioms bookAuthorSphereAmbientProjection_complex_scale
end CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection

