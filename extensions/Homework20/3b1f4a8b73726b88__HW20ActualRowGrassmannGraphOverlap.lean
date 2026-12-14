import CannasHarness.HW20ActualRowGrassmannGraphLocalChart
import CannasHarness.HW20ActualRowGrassmannGraphChange
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Exact overlaps of the already accepted actual local HW20(1) graph
charts. Restrict the two-center fractional expression to the genuine
overlap, not the entire determinant domain or a new quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlap

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

private theorem graphOrbit_has_rep (A : Z) (q : ↥(actualRowGraphOrbitWindow A)) :
    ∃ B : Z, actualRowOrbitProject B = q.val ∧ B ∈ actualRowGraphWindow A ∧
      actualRowGraphOrbitParameter A q = actualRowGraphParameter A B := by
  let B := Classical.choose q.property
  have hB := (Classical.choose_spec q.property).1
  have hq := (Classical.choose_spec q.property).2
  have hs : q = ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩ := Subtype.ext hq.symm
  exact ⟨B,hq,hB,(congrArg (actualRowGraphOrbitParameter A) hs).trans
    (actualRowGraphOrbitParameter_class A B hB)⟩

/-- The existing equality for physical representatives reflects exact
orbit equality on the actual determinant-window subtype. -/
theorem actualRowGraphOrbitParameter_injective (A : Z) :
    Function.Injective (actualRowGraphOrbitParameter A) := by
  intro q r h
  obtain ⟨B,hq,hB,heq⟩ := graphOrbit_has_rep A q
  obtain ⟨D,hr,hD,her⟩ := graphOrbit_has_rep A r
  have he : actualRowGraphParameter A B = actualRowGraphParameter A D := heq.symm.trans (h.trans her)
  exact Subtype.ext (hq.symm.trans (((actualRowGraphParameter_eq_iff_class A B D hB hD).mp he).trans hr))

variable {A : ActualRowZero ι κ} {C : ActualRowZero ι κ}
  {dA : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {dC : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) C}
  {eA : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A dA}
  {eC : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) C dC}
  {wA : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A dA eA}
  {wC : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) C dC eC}

def actualRowLocalGraphOverlap (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) : OpenPartialHomeomorph W W :=
  (actualRowGrassmannLocalGraphChart a).symm.trans (actualRowGrassmannLocalGraphChart c)

def actualRowLocalGraphOverlapDomain (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) : Set W :=
  (actualRowGrassmannLocalGraphChart a).target ∩
    (actualRowGraphChangeDomain A C ∩
      actualRowGraphChange A C ⁻¹' (actualRowGrassmannLocalGraphChart c).target)

theorem actualRowLocalGraphOverlap_reverse (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    (actualRowLocalGraphOverlap a c).symm = actualRowLocalGraphOverlap c a := by
  simp only [actualRowLocalGraphOverlap,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]

theorem actualRowLocalGraphOverlap_source_image (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    (actualRowLocalGraphOverlap a c).source = (actualRowGrassmannLocalGraphChart a) ''
      ((actualRowGrassmannLocalGraphChart a).source ∩ (actualRowGrassmannLocalGraphChart c).source) := by
  let G := actualRowGrassmannLocalGraphChart a
  let H := actualRowGrassmannLocalGraphChart c
  ext K
  constructor
  · intro h
    exact ⟨G.symm K,⟨G.map_target h.1,h.2⟩,G.right_inv h.1⟩
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    refine ⟨G.map_source hq,?_⟩
    change G.symm (G q) ∈ H.source
    rwa [G.left_inv hq]

theorem actualRowLocalGraphOverlap_apply (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) (K : W) (hK : K ∈ (actualRowLocalGraphOverlap a c).source) :
    actualRowLocalGraphOverlap a c K = actualRowGraphChange A C K := by
  let G := actualRowGrassmannLocalGraphChart a
  let H := actualRowGrassmannLocalGraphChart c
  let q := G.symm K
  have hqG : q ∈ G.source := G.map_target hK.1
  have hqH : q ∈ H.source := hK.2
  have hqA := actualRowGrassmannLocalGraphChart_source_subset a hqG
  have hqC := actualRowGrassmannLocalGraphChart_source_subset c hqH
  have hEq : actualRowGraphOrbitParameter A ⟨q,hqA⟩ = K :=
    actualRowGrassmannLocalGraphChart_inverse_readout a K hK.1
  change H q = actualRowGraphChange A C K
  calc
    _ = actualRowGraphOrbitParameter C ⟨q,hqC⟩ := actualRowGrassmannLocalGraphChart_apply c q hqH
    _ = actualRowGraphChange A C (actualRowGraphOrbitParameter A ⟨q,hqA⟩) :=
      actualRowGraphOrbitParameter_change A C q hqA hqC
    _ = _ := congrArg (actualRowGraphChange A C) hEq

/-- The overlap in the true source chart is exactly the nonzero pivot
open cut further by the other chart's true target under the genuine
fractional map. The converse uses actual orbit equality. -/
theorem actualRowLocalGraphOverlap_source (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    (actualRowLocalGraphOverlap a c).source = actualRowLocalGraphOverlapDomain a c := by
  let G := actualRowGrassmannLocalGraphChart a
  let H := actualRowGrassmannLocalGraphChart c
  ext K
  constructor
  · intro hK
    let q := G.symm K
    have hqG : q ∈ G.source := G.map_target hK.1
    have hqH : q ∈ H.source := hK.2
    have hA := actualRowGrassmannLocalGraphChart_source_subset a hqG
    have hC := actualRowGrassmannLocalGraphChart_source_subset c hqH
    have hB := (actualRowGraphOrbitWindow_change_iff A C q hA).mp hC
    have hEq : actualRowGraphOrbitParameter A ⟨q,hA⟩ = K :=
      actualRowGrassmannLocalGraphChart_inverse_readout a K hK.1
    change K ∈ G.target ∧
      K ∈ actualRowGraphChangeDomain A C ∧ actualRowGraphChange A C K ∈ H.target
    refine ⟨hK.1,?_ ,?_⟩
    · rwa [hEq] at hB
    · rw [← actualRowLocalGraphOverlap_apply a c K hK]
      exact H.map_source hqH
  · intro hK
    have hG : K ∈ G.target := hK.1
    have hD : K ∈ actualRowGraphChangeDomain A C := hK.2.1
    have hH : actualRowGraphChange A C K ∈ H.target := hK.2.2
    let q := G.symm K
    let r := H.symm (actualRowGraphChange A C K)
    have hqG : q ∈ G.source := G.map_target hG
    have hrH : r ∈ H.source := H.map_target hH
    have hqA := actualRowGrassmannLocalGraphChart_source_subset a hqG
    have hrC := actualRowGrassmannLocalGraphChart_source_subset c hrH
    have hqEq : actualRowGraphOrbitParameter A ⟨q,hqA⟩ = K :=
      actualRowGrassmannLocalGraphChart_inverse_readout a K hG
    have hqC : q ∈ actualRowGraphOrbitWindow C := by
      apply (actualRowGraphOrbitWindow_change_iff A C q hqA).mpr
      rwa [hqEq]
    have hrEq : actualRowGraphOrbitParameter C ⟨r,hrC⟩ = actualRowGraphChange A C K :=
      actualRowGrassmannLocalGraphChart_inverse_readout c _ hH
    have he : actualRowGraphOrbitParameter C ⟨q,hqC⟩ = actualRowGraphOrbitParameter C ⟨r,hrC⟩ :=
      (actualRowGraphOrbitParameter_change A C q hqA hqC).trans
        ((congrArg (actualRowGraphChange A C) hqEq).trans hrEq.symm)
    have hqr : q = r := congrArg Subtype.val (actualRowGraphOrbitParameter_injective C he)
    have hqH : q ∈ H.source := by rwa [hqr]
    exact ⟨hG,hqH⟩

theorem actualRowLocalGraphOverlap_target (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    (actualRowLocalGraphOverlap a c).target = actualRowLocalGraphOverlapDomain c a := by
  change (actualRowLocalGraphOverlap a c).symm.source = _
  rw [actualRowLocalGraphOverlap_reverse,actualRowLocalGraphOverlap_source]

theorem actualRowLocalGraphOverlapDomain_open (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) : IsOpen (actualRowLocalGraphOverlapDomain a c) := by
  rw [← actualRowLocalGraphOverlap_source]
  exact (actualRowLocalGraphOverlap a c).open_source

theorem actualRowLocalGraphOverlap_symm_apply (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) (K : W) (hK : K ∈ (actualRowLocalGraphOverlap a c).target) :
    (actualRowLocalGraphOverlap a c).symm K = actualRowGraphChange C A K := by
  change K ∈ (actualRowLocalGraphOverlap a c).symm.source at hK
  rw [actualRowLocalGraphOverlap_reverse] at hK ⊢
  exact actualRowLocalGraphOverlap_apply c a K hK

theorem actualRowLocalGraphOverlap_change_mapsTo (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    Set.MapsTo (actualRowGraphChange A C) (actualRowLocalGraphOverlapDomain a c)
      (actualRowLocalGraphOverlapDomain c a) := by
  intro K hK
  rw [← actualRowLocalGraphOverlap_source] at hK
  rw [← actualRowLocalGraphOverlap_target,← actualRowLocalGraphOverlap_apply a c K hK]
  exact (actualRowLocalGraphOverlap a c).map_source hK

/-- The actual two restricted rational maps are two-sided inverses on
the exact genuine domains; the reversed statement swaps the centers. -/
theorem actualRowLocalGraphOverlap_change_leftInv (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    Set.LeftInvOn (actualRowGraphChange C A) (actualRowGraphChange A C)
      (actualRowLocalGraphOverlapDomain a c) := by
  intro K hK
  rw [← actualRowLocalGraphOverlap_source] at hK
  have ht := (actualRowLocalGraphOverlap a c).map_source hK
  rw [← actualRowLocalGraphOverlap_apply a c K hK,← actualRowLocalGraphOverlap_symm_apply a c _ ht]
  exact (actualRowLocalGraphOverlap a c).left_inv hK

#print axioms actualRowGraphOrbitParameter_injective
#print axioms actualRowLocalGraphOverlap_reverse
#print axioms actualRowLocalGraphOverlap_source_image
#print axioms actualRowLocalGraphOverlap_apply
#print axioms actualRowLocalGraphOverlap_source
#print axioms actualRowLocalGraphOverlap_target
#print axioms actualRowLocalGraphOverlapDomain_open
#print axioms actualRowLocalGraphOverlap_symm_apply
#print axioms actualRowLocalGraphOverlap_change_mapsTo
#print axioms actualRowLocalGraphOverlap_change_leftInv
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlap
