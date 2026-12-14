import CannasHarness.HW20ActualRowGrassmannGraphOverlap
import CannasHarness.HW20ActualRowGrassmannGraphChangeAnalytic

/-! Analyticity of the actual restricted native HW20(1) graph overlaps,
and of their literal adjoint-column coordinates on exactly the
corresponding open domains. This is not a new atlas declaration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapAnalytic

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeAnalytic
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => Matrix Jidx ι ℂ

variable {A : ActualRowZero ι κ} {C : ActualRowZero ι κ}
  {dA : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {dC : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) C}
  {eA : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A dA}
  {eC : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) C dC}
  {wA : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A dA eA}
  {wC : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) C dC eC}

theorem actualRowLocalGraphOverlap_analytic (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    AnalyticOnNhd ℂ (actualRowLocalGraphOverlap a c : W → W) (actualRowLocalGraphOverlap a c).source := by
  intro K hK
  have hS := hK
  rw [actualRowLocalGraphOverlap_source] at hS
  have hD : K ∈ actualRowGraphChangeDomain A C := hS.2.1
  have he : actualRowGraphChange A C =ᶠ[𝓝 K] (actualRowLocalGraphOverlap a c : W → W) := by
    filter_upwards [(actualRowLocalGraphOverlap a c).open_source.mem_nhds hK] with L hL
    exact (actualRowLocalGraphOverlap_apply a c L hL).symm
  exact (actualRowGraphChange_complexAnalytic A C K hD).congr he

theorem actualRowLocalGraphOverlap_symm_analytic (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    AnalyticOnNhd ℂ ((actualRowLocalGraphOverlap a c).symm : W → W)
      (actualRowLocalGraphOverlap a c).target := by
  change AnalyticOnNhd ℂ ((actualRowLocalGraphOverlap a c).symm : W → W)
    (actualRowLocalGraphOverlap a c).symm.source
  rw [actualRowLocalGraphOverlap_reverse]
  exact actualRowLocalGraphOverlap_analytic c a

theorem actualRowLocalGraphOverlap_realAnalytic (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    AnalyticOnNhd ℝ (actualRowLocalGraphOverlap a c : W → W) (actualRowLocalGraphOverlap a c).source :=
  (actualRowLocalGraphOverlap_analytic a c).restrictScalars

/-- Re-express the same true local overlap in adjoint-column variables,
without replacing the underlying manifold or chart domain. -/
def actualColumnLocalGraphOverlap (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) (L : V) : V :=
  (actualRowLocalGraphOverlap a c Lᴴ)ᴴ

def actualColumnLocalGraphOverlapDomain (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) : Set V :=
  (fun L : V ↦ Lᴴ) ⁻¹' actualRowLocalGraphOverlapDomain a c

theorem actualColumnLocalGraphOverlapDomain_open (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) : IsOpen (actualColumnLocalGraphOverlapDomain a c) :=
  (actualRowLocalGraphOverlapDomain_open a c).preimage continuous_id.matrix_conjTranspose

private theorem actualColumnLocalGraphOverlap_row_mem (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) {L : V} (hL : L ∈ actualColumnLocalGraphOverlapDomain a c) :
    Lᴴ ∈ (actualRowLocalGraphOverlap a c).source := by
  rw [actualRowLocalGraphOverlap_source]
  exact hL

theorem actualColumnLocalGraphOverlap_apply (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) (L : V) (hL : L ∈ actualColumnLocalGraphOverlapDomain a c) :
    actualColumnLocalGraphOverlap a c L = actualColumnGraphChange A C L := by
  rw [actualColumnLocalGraphOverlap,actualRowLocalGraphOverlap_apply a c _ (actualColumnLocalGraphOverlap_row_mem a c hL),
    ← actualColumnGraphChange_adjoint,Matrix.conjTranspose_conjTranspose]

theorem actualColumnLocalGraphOverlap_analytic (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    AnalyticOnNhd ℂ (actualColumnLocalGraphOverlap a c) (actualColumnLocalGraphOverlapDomain a c) := by
  intro L hL
  have hRow : Lᴴ ∈ actualRowLocalGraphOverlapDomain a c := hL
  have hd := (actualColumnGraphChangeDomain_adjoint A C Lᴴ).mpr hRow.2.1
  have hD : L ∈ actualColumnGraphChangeDomain A C := by
    rwa [Matrix.conjTranspose_conjTranspose] at hd
  have he : actualColumnGraphChange A C =ᶠ[𝓝 L] actualColumnLocalGraphOverlap a c := by
    filter_upwards [(actualColumnLocalGraphOverlapDomain_open a c).mem_nhds hL] with K hK
    exact (actualColumnLocalGraphOverlap_apply a c K hK).symm
  exact (actualColumnGraphChange_complexAnalytic A C L hD).congr he

theorem actualColumnLocalGraphOverlap_realAnalytic (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    AnalyticOnNhd ℝ (actualColumnLocalGraphOverlap a c) (actualColumnLocalGraphOverlapDomain a c) :=
  (actualColumnLocalGraphOverlap_analytic a c).restrictScalars

theorem actualColumnLocalGraphOverlap_mapsTo (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    MapsTo (actualColumnLocalGraphOverlap a c) (actualColumnLocalGraphOverlapDomain a c)
      (actualColumnLocalGraphOverlapDomain c a) := by
  intro L hL
  have h := (actualRowLocalGraphOverlap a c).map_source (actualColumnLocalGraphOverlap_row_mem a c hL)
  change (actualColumnLocalGraphOverlap a c L)ᴴ ∈ actualRowLocalGraphOverlapDomain c a
  rw [← actualRowLocalGraphOverlap_target,actualColumnLocalGraphOverlap,Matrix.conjTranspose_conjTranspose]
  exact h

theorem actualColumnLocalGraphOverlap_leftInv (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    LeftInvOn (actualColumnLocalGraphOverlap c a) (actualColumnLocalGraphOverlap a c)
      (actualColumnLocalGraphOverlapDomain a c) := by
  intro L hL
  unfold actualColumnLocalGraphOverlap
  rw [Matrix.conjTranspose_conjTranspose,← actualRowLocalGraphOverlap_reverse a c,
    (actualRowLocalGraphOverlap a c).left_inv (actualColumnLocalGraphOverlap_row_mem a c hL),
    Matrix.conjTranspose_conjTranspose]

#print axioms actualRowLocalGraphOverlap_analytic
#print axioms actualRowLocalGraphOverlap_symm_analytic
#print axioms actualRowLocalGraphOverlap_realAnalytic
#print axioms actualColumnLocalGraphOverlapDomain_open
#print axioms actualColumnLocalGraphOverlap_apply
#print axioms actualColumnLocalGraphOverlap_analytic
#print axioms actualColumnLocalGraphOverlap_realAnalytic
#print axioms actualColumnLocalGraphOverlap_mapsTo
#print axioms actualColumnLocalGraphOverlap_leftInv
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapAnalytic
