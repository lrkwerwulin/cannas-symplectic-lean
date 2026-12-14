import CannasHarness.HW20ActualRowSaturatedSlice
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Constructions
import Mathlib.GroupTheory.GroupAction.Defs

/-! HW20(1), actual quotient chart on one verified open row saturation.
This is the stock orbit quotient of the literal left unitary action on
AAᴴ=I with its inherited quotient topology. No smooth structure on the
whole quotient and no comparison to the archived covector carrier are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable section
open Function Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowQuotientChart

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
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "IM" => (𝓘(ℝ,M))

/-- Merely the original literal multiplication as a stock MulAction
instance, for naming the original orbit quotient. -/
@[reducible] def actualRowOrbitMulAction (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    MulAction (Matrix.unitaryGroup ι ℂ) (ActualRowZero ι κ) where
  smul := actualUnitaryRowMultiply
  one_smul := actualUnitaryOrbit_one
  mul_smul := actualRowMultiply_mul

local instance orbitMulAction : MulAction G Z := actualRowOrbitMulAction ι κ

/-- Stock orbit quotient of the original actual matrix row level. -/
abbrev ActualRowOrbitQuotient (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  MulAction.orbitRel.Quotient (Matrix.unitaryGroup ι ℂ) (ActualRowZero ι κ)

local notation "Q" => ActualRowOrbitQuotient ι κ

def actualRowOrbitProject (B : Z) : Q :=
  @Quotient.mk' Z (MulAction.orbitRel G Z) B

theorem actualRowOrbitProject_isQuotientMap : IsQuotientMap (actualRowOrbitProject : Z → Q) :=
  isQuotientMap_quotient_mk'

theorem actualRowOrbitProject_eq_iff (B C : Z) :
    actualRowOrbitProject B = actualRowOrbitProject C ↔
      ∃ g : G, actualUnitaryRowMultiply g B = C := by
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
  · intro h
    exact (Quotient.sound h).symm

local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- The actual projection of this one original open saturation into
the stock topological orbit quotient. -/
def actualRowOrbitNeighborhood (w : ActualRowSaturatedSliceWindow A d e) : Set Q :=
  actualRowOrbitProject '' actualRowSaturatedSliceNeighborhood A d e w

theorem actualRowOrbitNeighborhood_preimage (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowOrbitProject ⁻¹' actualRowOrbitNeighborhood w =
      actualRowSaturatedSliceNeighborhood A d e w := by
  ext B
  constructor
  · rintro ⟨C,hC,hq⟩
    obtain ⟨g,rfl⟩ := (actualRowOrbitProject_eq_iff C B).mp hq
    exact actualRowSaturatedSliceNeighborhood_invariant A d e w C hC g
  · intro hB
    exact ⟨B,hB,rfl⟩

theorem actualRowOrbitNeighborhood_open (w : ActualRowSaturatedSliceWindow A d e) : IsOpen (actualRowOrbitNeighborhood w) := by
  apply (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).isCoinducing.isOpen_preimage.mp
  rw [actualRowOrbitNeighborhood_preimage]
  exact actualRowSaturatedSliceNeighborhood_open A d e w

/-- Unique original horizontal representative on the true saturation,
with a default outside it which is never used in a transition. -/
def actualRowSaturationReadout (w : ActualRowSaturatedSliceWindow A d e) (B : Z) : ActualRowHorizontal A := by
  classical
  exact if hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w then
    Classical.choose (actualRowSaturatedSliceNeighborhood_unique A d e w B hB)
  else 0

theorem actualRowSaturationReadout_spec (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    actualRowSaturationReadout w B ∈ w.horizontal ∧
      ∃ g : G, actualUnitaryRowMultiply g
        (actualRowGaugeSliceParameter A d (actualRowSaturationReadout w B)) = B := by
  rw [actualRowSaturationReadout,dif_pos hB]
  exact (Classical.choose_spec (actualRowSaturatedSliceNeighborhood_unique A d e w B hB)).1

theorem actualRowSaturationReadout_eq (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w)
    (x : ActualRowHorizontal A) (hx : x ∈ w.horizontal) (u : G)
    (hu : actualUnitaryRowMultiply u (actualRowGaugeSliceParameter A d x) = B) :
    actualRowSaturationReadout w B = x := by
  rw [actualRowSaturationReadout,dif_pos hB]
  exact ((Classical.choose_spec (actualRowSaturatedSliceNeighborhood_unique A d e w B hB)).2
    x ⟨hx,u,hu⟩).symm

/-- In an actual translated product chart the invariant coordinate is
literally the horizontal coordinate of the inverse. -/
theorem actualRowSaturationReadout_translated (w : ActualRowSaturatedSliceWindow A d e) (g : G) (B : Z)
    (hB : B ∈ (actualRowSaturatedSliceTranslatedChart A d e w g).target) :
    actualRowSaturationReadout w B = ((actualRowSaturatedSliceTranslatedChart A d e w g).symm B).1 := by
  let T := actualRowSaturatedSliceTranslatedChart A d e w g
  let p := T.symm B
  have hW : B ∈ actualRowSaturatedSliceNeighborhood A d e w := by
    rw [actualRowSaturatedSliceTranslatedChart_cover]
    exact mem_iUnion.mpr ⟨g,hB⟩
  have hp : p ∈ T.source := T.map_target hB
  have hpp : p ∈ w.horizontal ×ˢ w.unitary := by
    rwa [actualRowSaturatedSliceTranslatedChart_source] at hp
  refine actualRowSaturationReadout_eq w B hW p.1 hpp.1
    (g * (actualUnitaryIdentityChart ι).symm p.2) ?_
  exact (actualRowSaturatedSliceTranslatedChart_apply A d e w g p hp).symm.trans (T.right_inv hB)

theorem actualRowSaturationReadout_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffOn IM 𝓘(ℝ,ActualRowHorizontal A) ∞ (actualRowSaturationReadout w)
      (actualRowSaturatedSliceNeighborhood A d e w) := by
  intro B hB
  rw [actualRowSaturatedSliceTranslatedChart_cover] at hB
  obtain ⟨g,hg⟩ := mem_iUnion.mp hB
  let T := actualRowSaturatedSliceTranslatedChart A d e w g
  have hproj : ContMDiff 𝓘(ℝ,ActualRowHorizontal A × N) 𝓘(ℝ,ActualRowHorizontal A) ∞
      (Prod.fst : ActualRowHorizontal A × N → ActualRowHorizontal A) := contDiff_fst.contMDiff
  have hOn : ContMDiffOn IM 𝓘(ℝ,ActualRowHorizontal A) ∞ (fun C : Z ↦ (T.symm C).1) T.target :=
    hproj.comp_contMDiffOn (actualRowSaturatedSliceTranslatedChart_inverse_smooth A d e w g)
  have hT := hOn.contMDiffAt (T.open_target.mem_nhds hg)
  have hEq : actualRowSaturationReadout w =ᶠ[𝓝 B] (fun C : Z ↦ (T.symm C).1) := by
    filter_upwards [T.open_target.mem_nhds hg] with C hC
    exact actualRowSaturationReadout_translated w g C hC
  exact (hT.congr_of_eventuallyEq hEq).contMDiffWithinAt

/-- Genuine intrinsic smoothness of the physical section on this
restricted horizontal window, from the exact action×slice chart at
unitary coordinate zero rather than an assumed subtype theorem. -/
theorem actualRowSaturatedSliceSection_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffOn 𝓘(ℝ,ActualRowHorizontal A) IM ∞ (actualRowGaugeSliceParameter A d) w.horizontal := by
  let F := actualRowActionSliceProduct A d e
  have hJ : ContDiff ℝ ∞ (fun x : ActualRowHorizontal A ↦ (x,(0 : N))) :=
    contDiff_id.prodMk contDiff_const
  have h := (actualRowActionSliceProduct_smooth A d e).comp hJ.contMDiff.contMDiffOn
    (fun x hx ↦ w.product_source (show (x,(0 : N)) ∈ w.horizontal ×ˢ w.unitary from ⟨hx,w.zero_unitary⟩))
  apply h.congr
  intro x hx
  change actualRowGaugeSliceParameter A d x = F (x,0)
  rw [actualRowActionSliceProduct_apply A d e (x,0) (w.product_source ⟨hx,w.zero_unitary⟩)]
  change actualRowGaugeSliceParameter A d x =
    actualUnitaryRowMultiply ((actualUnitaryIdentityChart ι).symm 0) (actualRowGaugeSliceParameter A d x)
  rw [actualUnitaryIdentityChart_symm_zero,actualUnitaryOrbit_one]

/-- Actual section followed by the actual orbit projection. -/
def actualRowSliceQuotient (w : ActualRowSaturatedSliceWindow A d e) :
    ↥w.horizontal → ↥(actualRowOrbitNeighborhood w) :=
  fun x ↦ ⟨actualRowOrbitProject (actualRowGaugeSliceParameter A d x.val),by
    refine ⟨actualRowGaugeSliceParameter A d x.val,?_ ,rfl⟩
    exact ⟨1,x.val,x.property,actualUnitaryOrbit_one _⟩⟩

theorem actualRowSliceQuotient_bijective (w : ActualRowSaturatedSliceWindow A d e) : Bijective (actualRowSliceQuotient w) := by
  constructor
  · intro x y h
    have hq := congrArg Subtype.val h
    obtain ⟨g,hg⟩ := (actualRowOrbitProject_eq_iff _ _).mp hq
    exact Subtype.ext (w.full_orbit x.val x.property y.val y.property g hg).1
  · intro p
    obtain ⟨B,hB,hq⟩ := p.property
    obtain ⟨g,x,hx,h⟩ := hB
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change actualRowOrbitProject (actualRowGaugeSliceParameter A d x) = p.val
    exact ((actualRowOrbitProject_eq_iff _ _).mpr ⟨g,h⟩).trans hq

theorem actualRowSliceQuotient_continuous (w : ActualRowSaturatedSliceWindow A d e) : Continuous (actualRowSliceQuotient w) := by
  have hs : Continuous (fun x : ↥w.horizontal ↦ actualRowGaugeSliceParameter A d x.val) :=
    (actualRowSaturatedSliceSection_smooth w).continuousOn.restrict
  exact (actualRowOrbitProject_isQuotientMap.continuous.comp hs).subtype_mk _

/-- Genuine homeomorphism from the true open horizontal window to its
actual open quotient neighborhood. Inverse continuity is descended
using the restriction of the original quotient, not a transferred topology. -/
def actualRowOrbitNeighborhoodHomeomorph (w : ActualRowSaturatedSliceWindow A d e) :
    ↥w.horizontal ≃ₜ ↥(actualRowOrbitNeighborhood w) := by
  let E := Equiv.ofBijective (actualRowSliceQuotient w) (actualRowSliceQuotient_bijective w)
  let U := actualRowOrbitNeighborhood w
  let q : Z → Q := actualRowOrbitProject
  let π := U.restrictPreimage q
  have hπ : IsQuotientMap π := actualRowOrbitProject_isQuotientMap.restrictPreimage_isOpen
    (actualRowOrbitNeighborhood_open w)
  have hB (B : ↥(q ⁻¹' U)) : B.val ∈ actualRowSaturatedSliceNeighborhood A d e w := by
    have h := B.property
    change B.val ∈ actualRowOrbitProject ⁻¹' actualRowOrbitNeighborhood w at h
    exact (Set.ext_iff.mp (actualRowOrbitNeighborhood_preimage w) B.val).mp h
  let r : ↥(q ⁻¹' U) → ↥w.horizontal :=
    fun B ↦ ⟨actualRowSaturationReadout w B.val,(actualRowSaturationReadout_spec w B.val (hB B)).1⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    have hm : q ⁻¹' U ⊆ actualRowSaturatedSliceNeighborhood A d e w :=
      fun B h ↦ hB ⟨B,h⟩
    exact ((actualRowSaturationReadout_smooth w).continuousOn.mono hm).restrict
  have hrEq : E.symm ∘ π = r := by
    funext B
    apply E.injective
    change E (E.symm (π B)) = E (r B)
    rw [E.apply_symm_apply]
    apply Subtype.ext
    change q B.val = q (actualRowGaugeSliceParameter A d (actualRowSaturationReadout w B.val))
    obtain ⟨g,hg⟩ := (actualRowSaturationReadout_spec w B.val (hB B)).2
    exact ((actualRowOrbitProject_eq_iff _ _).mpr ⟨g,hg⟩).symm
  have hc : Continuous E.symm := hπ.continuous_iff.mpr (hrEq.symm ▸ hr)
  exact ⟨E,actualRowSliceQuotient_continuous w,hc⟩

theorem actualRowOrbitNeighborhoodHomeomorph_apply (w : ActualRowSaturatedSliceWindow A d e) (x : ↥w.horizontal) :
    ((actualRowOrbitNeighborhoodHomeomorph w) x).val =
      actualRowOrbitProject (actualRowGaugeSliceParameter A d x.val) := rfl

/-- The coordinate of the actual orbit of B is exactly the genuine
unique horizontal representative, not just some inverse chart point. -/
theorem actualRowOrbitNeighborhoodHomeomorph_symm_class (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    ((actualRowOrbitNeighborhoodHomeomorph w).symm ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩).val =
      actualRowSaturationReadout w B := by
  let E := actualRowOrbitNeighborhoodHomeomorph w
  have h := actualRowSaturationReadout_spec w B hB
  let x : ↥w.horizontal := ⟨actualRowSaturationReadout w B,h.1⟩
  have he : E x = (⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩ : ↥(actualRowOrbitNeighborhood w)) := by
    apply Subtype.ext
    rw [show E = actualRowOrbitNeighborhoodHomeomorph w from rfl,
      actualRowOrbitNeighborhoodHomeomorph_apply]
    exact (actualRowOrbitProject_eq_iff _ _).mpr h.2
  exact congrArg Subtype.val ((congrArg (E.symm : _ → _) he).symm.trans (E.symm_apply_apply x))

#print axioms actualRowOrbitProject_eq_iff
#print axioms actualRowOrbitNeighborhood_preimage
#print axioms actualRowOrbitNeighborhood_open
#print axioms actualRowSaturationReadout_translated
#print axioms actualRowSaturationReadout_smooth
#print axioms actualRowSaturatedSliceSection_smooth
#print axioms actualRowOrbitNeighborhoodHomeomorph_apply
#print axioms actualRowOrbitNeighborhoodHomeomorph_symm_class
end CannasHarness.Smooth.HW20ActualRowQuotientChart
