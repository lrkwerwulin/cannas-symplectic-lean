import CannasHarness.HW20ActualRowOrbitWindow
import CannasHarness.HW20ActualRowActionSliceProduct
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Honest neighborhoods for the original HW20(1) row orbits. Shrink
the actual physical slice using the literal row-pair exclusion;
uniqueness is for the entire stock unitary orbit, not just the
identity neighborhood. Translate the genuine original-chart product
window to cover the full open saturation. No quotient atlas is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowSaturatedSlice

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowOrbitWindow

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ
local notation "IM" => (𝓘(ℝ,M))

structure ActualRowSaturatedSliceWindow (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) where
  horizontal : Set (ActualRowHorizontal A)
  unitary : Set N
  open_horizontal : IsOpen horizontal
  open_unitary : IsOpen unitary
  zero_horizontal : 0 ∈ horizontal
  zero_unitary : 0 ∈ unitary
  product_source : horizontal ×ˢ unitary ⊆ (actualRowActionSliceProduct A d e).source
  full_orbit :
    ∀ x ∈ horizontal, ∀ y ∈ horizontal, ∀ g : G,
      actualUnitaryRowMultiply g (actualRowGaugeSliceParameter A d x) =
        actualRowGaugeSliceParameter A d y → x = y ∧ g = 1

/-- The small identity chart gives the product rectangle; the relative
unitary of any nearby actual rows lies in its prescribed identity
window. This supplies whole-orbit, not just in-window, uniqueness. -/
theorem actualRowSaturatedSliceWindow_nonempty (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) :
    Nonempty (ActualRowSaturatedSliceWindow A d e) := by
  let H := ActualRowHorizontal A
  let F := actualRowActionSliceProduct A d e
  let I := actualUnitaryIdentityChart ι
  let s := actualRowGaugeSliceParameter A d
  have hF0 : (0 : H × N) ∈ F.source := (actualRowActionSliceProduct_center A d e).1
  obtain ⟨W,V,hW,hV,hW0,hV0,hWV⟩ := isOpen_prod_iff.mp F.open_source (0 : H) (0 : N) hF0
  let U := I.source ∩ I ⁻¹' V
  have hU : IsOpen U := I.isOpen_inter_preimage hV
  have hI1 : (1 : G) ∈ I.source := actualUnitaryIdentityChart_one_source (ι := ι)
  have hU1 : (1 : G) ∈ U := by
    refine ⟨hI1,?_⟩
    change I 1 ∈ V
    rw [show I 1 = 0 from actualUnitaryIdentityChart_one (ι := ι)]
    exact hV0
  obtain ⟨O,hO,hOA,hAvoid⟩ := actualRowPair_smallUnitary A U hU hU1
  have hDom : W ⊆ actualRowGaugeSliceDomain A d := by
    intro x hx
    have h : (x,(0 : N)) ∈ F.source := hWV ⟨hx,hV0⟩
    have h' : (x,(0 : N)) ∈ e.chart.source := by
      rwa [actualRowActionSliceProduct_source] at h
    exact (e.source_inside h').1.1
  have hs : ContinuousOn s (actualRowGaugeSliceDomain A d) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (actualRowGaugeSliceParameter_smooth A d).continuousOn
  let W' := W ∩ s ⁻¹' O
  have hW' : IsOpen W' := (hs.mono hDom).isOpen_inter_preimage hW hO
  have hW'0 : (0 : H) ∈ W' := by
    refine ⟨hW0,?_⟩
    change s 0 ∈ O
    rw [show s 0 = A from actualRowGaugeSliceParameter_center A d]
    exact hOA
  have hWV' : W' ×ˢ V ⊆ F.source := fun _ hp ↦ hWV ⟨hp.1.1,hp.2⟩
  refine ⟨⟨W',V,hW',hV,hW'0,hV0,hWV',?_⟩⟩
  intro x hx y hy g h
  have hg : g ∈ U := hAvoid (s x) hx.2 (s y) hy.2 g h
  let u := I g
  have hu : u ∈ V := hg.2
  have hxF : (x,u) ∈ F.source := hWV' ⟨hx,hu⟩
  have hyF : (y,(0 : N)) ∈ F.source := hWV' ⟨hy,hV0⟩
  have hxu : F (x,u) = actualUnitaryRowMultiply g (s x) := by
    rw [actualRowActionSliceProduct_apply A d e (x,u) hxF]
    change actualUnitaryRowMultiply (I.symm (I g)) (s x) = _
    rw [I.left_inv hg.1]
  have hy0 : F (y,(0 : N)) = s y := by
    rw [actualRowActionSliceProduct_apply A d e (y,0) hyF]
    change actualUnitaryRowMultiply (I.symm 0) (s y) = _
    rw [actualUnitaryIdentityChart_symm_zero,actualUnitaryOrbit_one]
  have heq : (x,u) = (y,(0 : N)) :=
    F.injOn hxF hyF (hxu.trans (h.trans hy0.symm))
  refine ⟨congrArg Prod.fst heq,?_⟩
  have hg0 : I g = 0 := congrArg Prod.snd heq
  calc
    g = I.symm (I g) := (I.left_inv hg.1).symm
    _ = I.symm 0 := congrArg (fun z : N ↦ I.symm z) hg0
    _ = 1 := actualUnitaryIdentityChart_symm_zero

/-- The full stock-unitary saturation of the actual physical
slice over the shrunken horizontal window. -/
def actualRowSaturatedSliceNeighborhood (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) : Set Z :=
  {B | ∃ g : G, ∃ x ∈ w.horizontal,
    actualUnitaryRowMultiply g (actualRowGaugeSliceParameter A d x) = B}

def actualRowSaturatedSliceSeed (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) : Set Z :=
  actualRowActionSliceProduct A d e '' (w.horizontal ×ˢ w.unitary)

theorem actualRowSaturatedSliceSeed_open (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    IsOpen (actualRowSaturatedSliceSeed A d e w) :=
  (actualRowActionSliceProduct A d e).isOpen_image_of_subset_source
    (w.open_horizontal.prod w.open_unitary) w.product_source

theorem actualRowSaturatedSlice_parameter_in_seed (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e)
    (x : ActualRowHorizontal A) (hx : x ∈ w.horizontal) :
    actualRowGaugeSliceParameter A d x ∈ actualRowSaturatedSliceSeed A d e w := by
  refine ⟨(x,0),⟨hx,w.zero_unitary⟩,?_⟩
  rw [actualRowActionSliceProduct_apply A d e (x,0) (w.product_source ⟨hx,w.zero_unitary⟩)]
  change actualUnitaryRowMultiply ((actualUnitaryIdentityChart ι).symm 0)
    (actualRowGaugeSliceParameter A d x) = actualRowGaugeSliceParameter A d x
  rw [actualUnitaryIdentityChart_symm_zero,actualUnitaryOrbit_one]

theorem actualRowSaturatedSliceSeed_subset (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowSaturatedSliceSeed A d e w ⊆ actualRowSaturatedSliceNeighborhood A d e w := by
  rintro B ⟨p,hp,rfl⟩
  refine ⟨(actualUnitaryIdentityChart ι).symm p.2,p.1,hp.1,?_⟩
  exact (actualRowActionSliceProduct_apply A d e p (w.product_source hp)).symm

theorem actualRowSaturatedSliceNeighborhood_eq (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowSaturatedSliceNeighborhood A d e w =
      actualRowSaturate (actualRowSaturatedSliceSeed A d e w) := by
  ext B
  constructor
  · rintro ⟨g,x,hx,rfl⟩
    exact (actualRowSaturate_mem_iff _ _).mpr ⟨g,_,actualRowSaturatedSlice_parameter_in_seed A d e w x hx,rfl⟩
  · intro h
    obtain ⟨g,C,hC,rfl⟩ := (actualRowSaturate_mem_iff _ _).mp h
    obtain ⟨u,x,hx,rfl⟩ := actualRowSaturatedSliceSeed_subset A d e w hC
    exact ⟨g * u,x,hx,actualRowMultiply_mul g u (actualRowGaugeSliceParameter A d x)⟩

/-- The actual saturated set is open because its genuine local product
seed is open and all actual left translations are homeomorphisms. -/
theorem actualRowSaturatedSliceNeighborhood_open (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    IsOpen (actualRowSaturatedSliceNeighborhood A d e w) := by
  rw [actualRowSaturatedSliceNeighborhood_eq]
  exact actualRowSaturate_open (actualRowSaturatedSliceSeed_open A d e w)

theorem actualRowSaturatedSliceNeighborhood_center (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    A ∈ actualRowSaturatedSliceNeighborhood A d e w := by
  apply actualRowSaturatedSliceSeed_subset A d e w
  simpa only [actualRowGaugeSliceParameter_center] using
    actualRowSaturatedSlice_parameter_in_seed A d e w 0 w.zero_horizontal

theorem actualRowSaturatedSliceNeighborhood_invariant (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e)
    (B : Z) (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) (g : G) :
    actualUnitaryRowMultiply g B ∈ actualRowSaturatedSliceNeighborhood A d e w := by
  rw [actualRowSaturatedSliceNeighborhood_eq] at hB ⊢
  exact actualRowSaturate_forward hB g

/-- Each point of the full saturation has exactly one horizontal
representative, considering all stock unitary elements. -/
theorem actualRowSaturatedSliceNeighborhood_unique (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e)
    (B : Z) (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    ∃! x : ActualRowHorizontal A, x ∈ w.horizontal ∧
      ∃ g : G, actualUnitaryRowMultiply g (actualRowGaugeSliceParameter A d x) = B := by
  obtain ⟨g,x,hx,hg⟩ := hB
  refine ⟨x,⟨hx,g,hg⟩,?_⟩
  intro y hy
  obtain ⟨hy,k,hk⟩ := hy
  have h : actualUnitaryRowMultiply (g⁻¹ * k) (actualRowGaugeSliceParameter A d y) =
      actualRowGaugeSliceParameter A d x := by
    rw [actualRowMultiply_mul,hk,← hg,← actualRowMultiply_mul,inv_mul_cancel,actualUnitaryOrbit_one]
  exact (w.full_orbit y hy x hx (g⁻¹ * k) h).1

/-- The actual chart restricted to its open rectangle seed. -/
def actualRowSaturatedSliceSeedChart (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    OpenPartialHomeomorph (ActualRowHorizontal A × N) Z :=
  (actualRowActionSliceProduct A d e).restrOpen (w.horizontal ×ˢ w.unitary)
    (w.open_horizontal.prod w.open_unitary)

theorem actualRowSaturatedSliceSeedChart_source (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    (actualRowSaturatedSliceSeedChart A d e w).source = w.horizontal ×ˢ w.unitary :=
  inter_eq_right.mpr w.product_source

theorem actualRowSaturatedSliceSeedChart_target (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    (actualRowSaturatedSliceSeedChart A d e w).target = actualRowSaturatedSliceSeed A d e w := by
  rw [← (actualRowSaturatedSliceSeedChart A d e w).image_source_eq_target,
    actualRowSaturatedSliceSeedChart_source]
  rfl

/-- Translate the genuine seed chart by a fixed actual unitary, not
just its set of points. The translated targets cover the original
open saturated neighborhood. -/
def actualRowSaturatedSliceTranslatedChart (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e)
    (g : G) : OpenPartialHomeomorph (ActualRowHorizontal A × N) Z :=
  (actualRowSaturatedSliceSeedChart A d e w).trans (actualRowTranslate g).toOpenPartialHomeomorph

theorem actualRowSaturatedSliceTranslatedChart_target (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) (g : G) :
    (actualRowSaturatedSliceTranslatedChart A d e w g).target =
      actualRowTranslate g '' actualRowSaturatedSliceSeed A d e w := by
  rw [actualRowSaturatedSliceTranslatedChart,OpenPartialHomeomorph.trans_target'',
    Homeomorph.toOpenPartialHomeomorph_source,univ_inter,actualRowSaturatedSliceSeedChart_target]
  rfl

theorem actualRowSaturatedSliceTranslatedChart_cover (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowSaturatedSliceNeighborhood A d e w =
      ⋃ g : G, (actualRowSaturatedSliceTranslatedChart A d e w g).target := by
  rw [actualRowSaturatedSliceNeighborhood_eq]
  simp only [actualRowSaturatedSliceTranslatedChart_target,actualRowSaturate]


theorem actualRowSaturatedSliceTranslatedChart_source (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) (g : G) :
    (actualRowSaturatedSliceTranslatedChart A d e w g).source = w.horizontal ×ˢ w.unitary := by
  rw [actualRowSaturatedSliceTranslatedChart,OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,preimage_univ,inter_univ,
    actualRowSaturatedSliceSeedChart_source]

theorem actualRowSaturatedSliceTranslatedChart_apply (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e)
    (g : G) (p : ActualRowHorizontal A × N)
    (hp : p ∈ (actualRowSaturatedSliceTranslatedChart A d e w g).source) :
    actualRowSaturatedSliceTranslatedChart A d e w g p =
      actualUnitaryRowMultiply (g * (actualUnitaryIdentityChart ι).symm p.2)
        (actualRowGaugeSliceParameter A d p.1) := by
  rw [actualRowSaturatedSliceTranslatedChart_source] at hp
  change actualUnitaryRowMultiply g (actualRowActionSliceProduct A d e p) = _
  rw [actualRowActionSliceProduct_apply A d e p (w.product_source hp)]
  exact (actualRowMultiply_mul g ((actualUnitaryIdentityChart ι).symm p.2)
      (actualRowGaugeSliceParameter A d p.1)).symm

local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

theorem actualRowSaturatedSliceTranslatedChart_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (e : ActualRowActionSliceCoordinateChart A d) (w : ActualRowSaturatedSliceWindow A d e) (g : G) :
    ContMDiffOn 𝓘(ℝ,ActualRowHorizontal A × N) IM ∞
      (actualRowSaturatedSliceTranslatedChart A d e w g)
      (actualRowSaturatedSliceTranslatedChart A d e w g).source := by
  rw [actualRowSaturatedSliceTranslatedChart_source]
  exact (actualRowTranslate_smooth g).comp_contMDiffOn
    ((actualRowActionSliceProduct_smooth A d e).mono w.product_source)

theorem actualRowSaturatedSliceTranslatedChart_inverse_smooth (A : Z)
    (d : ActualRowGaugeCoordinateChart A) (e : ActualRowActionSliceCoordinateChart A d)
    (w : ActualRowSaturatedSliceWindow A d e) (g : G) :
    ContMDiffOn IM 𝓘(ℝ,ActualRowHorizontal A × N) ∞
      (actualRowSaturatedSliceTranslatedChart A d e w g).symm
      (actualRowSaturatedSliceTranslatedChart A d e w g).target := by
  let C := actualRowSaturatedSliceSeedChart A d e w
  have hC : ContMDiffOn IM 𝓘(ℝ,ActualRowHorizontal A × N) ∞ C.symm C.target :=
    (actualRowActionSliceProduct_inverse_smooth A d e).mono fun _ hp ↦ hp.1
  exact hC.comp (actualRowTranslate_inverse_smooth g).contMDiffOn fun _ hp ↦ hp.2

#print axioms actualRowSaturatedSliceWindow_nonempty
#print axioms actualRowSaturatedSliceSeed_open
#print axioms actualRowSaturatedSliceNeighborhood_eq
#print axioms actualRowSaturatedSliceNeighborhood_open
#print axioms actualRowSaturatedSliceNeighborhood_invariant
#print axioms actualRowSaturatedSliceNeighborhood_unique
#print axioms actualRowSaturatedSliceSeedChart_target
#print axioms actualRowSaturatedSliceTranslatedChart_cover
#print axioms actualRowSaturatedSliceTranslatedChart_apply
#print axioms actualRowSaturatedSliceTranslatedChart_smooth
#print axioms actualRowSaturatedSliceTranslatedChart_inverse_smooth
end CannasHarness.Smooth.HW20ActualRowSaturatedSlice
