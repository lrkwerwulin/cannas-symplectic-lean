import CannasHarness.HW20ActualRowQuotientSplit
import Mathlib.Topology.FiberBundle.Trivialization

/-! HW20(1) on the exact rectangular AAᴴ=I model. A section of the
genuine quotient chart recovers the entire unitary coordinate by the
literal product B·σ(πB)ᴴ. Unlike a small identity-window product,
this covers every element of the actual group over the chart open. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

noncomputable section
open Function Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowPrincipalProduct

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowQuotientSplit

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "π₀" => (actualRowOrbitProject : Z → Q)
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (CannasHarness.Smooth.HW20ActualRowComplement.ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IN" => (𝓘(ℝ,N))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance quotientCharted : ChartedSpace E Q :=
  CannasHarness.Smooth.HW20ActualRowQuotientAtlas.actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {e : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A d}

abbrev actualRowPrincipalBase (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) : Set Q :=
  (actualRowQuotientFixedChart w).source

abbrev actualRowPrincipalSource (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) : Set Z :=
  π₀ ⁻¹' actualRowPrincipalBase w

theorem actualRowPrincipalProject_mul (u : G) (B : Z) :
    π₀ (actualUnitaryRowMultiply u B) = π₀ B :=
  ((actualRowOrbitProject_eq_iff B (actualUnitaryRowMultiply u B)).mpr ⟨u,rfl⟩).symm

private theorem actualRowPrincipalPhase_mem (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) :
    B.val * (actualRowQuotientLocalSection w (π₀ B)).valᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  let C := actualRowQuotientLocalSection w (π₀ B)
  obtain ⟨u,hu⟩ := (actualRowOrbitProject_eq_iff C B).mp
    (actualRowQuotientLocalSection_rightInv w (show π₀ B ∈ actualRowPrincipalBase w from hB))
  change B.val * C.valᴴ ∈ Matrix.unitaryGroup ι ℂ
  rw [actualRowPair_matrix C B u hu]
  exact u.property

/-- The relative whole-group coordinate; the value at points off the
actual preimage of the chart open is irrelevant. -/
def actualRowPrincipalPhase (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) (B : Z) : G :=
  if hB : B ∈ actualRowPrincipalSource w then
    ⟨B.val * (actualRowQuotientLocalSection w (π₀ B)).valᴴ,actualRowPrincipalPhase_mem w B hB⟩
  else 1

theorem actualRowPrincipalPhase_val (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) :
    (actualRowPrincipalPhase w B).val = B.val * (actualRowQuotientLocalSection w (π₀ B)).valᴴ := by
  rw [actualRowPrincipalPhase,dif_pos hB]

theorem actualRowPrincipalPhase_eq_of_action (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) (u : G)
    (hu : actualUnitaryRowMultiply u (actualRowQuotientLocalSection w (π₀ B)) = B) :
    actualRowPrincipalPhase w B = u :=
  Subtype.ext ((actualRowPrincipalPhase_val w B hB).trans (actualRowPair_matrix _ _ _ hu))

theorem actualRowPrincipalPhase_recovers (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) :
    actualUnitaryRowMultiply (actualRowPrincipalPhase w B)
      (actualRowQuotientLocalSection w (π₀ B)) = B := by
  obtain ⟨u,hu⟩ := (actualRowOrbitProject_eq_iff (actualRowQuotientLocalSection w (π₀ B)) B).mp
    (actualRowQuotientLocalSection_rightInv w (show π₀ B ∈ actualRowPrincipalBase w from hB))
  rw [actualRowPrincipalPhase_eq_of_action w B hB u hu]
  exact hu

/-- Original action in the actual bundle chart acts by left
multiplication on the full group coordinate. -/
theorem actualRowPrincipalPhase_equivariant (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) (g : G) :
    actualRowPrincipalPhase w (actualUnitaryRowMultiply g B) =
      g * actualRowPrincipalPhase w B := by
  have hP := actualRowPrincipalProject_mul g B
  have hD : actualUnitaryRowMultiply g B ∈ actualRowPrincipalSource w := by
    change π₀ (actualUnitaryRowMultiply g B) ∈ actualRowPrincipalBase w
    rwa [hP]
  apply actualRowPrincipalPhase_eq_of_action w _ hD
  rw [hP,actualRowMultiply_mul,actualRowPrincipalPhase_recovers w B hB]

def actualRowPrincipalEval (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) (B : Z) : Q × G :=
  (π₀ B,actualRowPrincipalPhase w B)

def actualRowPrincipalReconstruct (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) (p : Q × G) : Z :=
  actualUnitaryRowMultiply p.2 (actualRowQuotientLocalSection w p.1)

theorem actualRowPrincipalReconstruct_project (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (p : Q × G) (hp : p.1 ∈ actualRowPrincipalBase w) :
    π₀ (actualRowPrincipalReconstruct w p) = p.1 :=
  (actualRowPrincipalProject_mul _ _).trans (actualRowQuotientLocalSection_rightInv w hp)

theorem actualRowPrincipalReconstruct_leftInv (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) :
    actualRowPrincipalReconstruct w (actualRowPrincipalEval w B) = B :=
  actualRowPrincipalPhase_recovers w B hB

theorem actualRowPrincipalReconstruct_rightInv (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (p : Q × G) (hp : p.1 ∈ actualRowPrincipalBase w) :
    actualRowPrincipalEval w (actualRowPrincipalReconstruct w p) = p := by
  let B := actualRowPrincipalReconstruct w p
  have hP : π₀ B = p.1 := actualRowPrincipalReconstruct_project w p hp
  have hB : B ∈ actualRowPrincipalSource w := by
    change π₀ B ∈ actualRowPrincipalBase w
    rwa [hP]
  apply Prod.ext hP
  apply actualRowPrincipalPhase_eq_of_action w B hB p.2
  rw [hP]
  rfl

theorem actualRowPrincipalPhase_continuousOn (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContinuousOn (actualRowPrincipalPhase w) (actualRowPrincipalSource w) := by
  let U := actualRowPrincipalBase w
  let V := actualRowPrincipalSource w
  let σ := actualRowQuotientLocalSection w
  let F : Z × Z → Matrix ι ι ℂ := fun p ↦ p.1.val * p.2.valᴴ
  have hπ : Continuous π₀ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).continuous
  have hσ : ContinuousOn σ U := (actualRowQuotientLocalSection_smooth w).continuousOn
  have hσπ : ContinuousOn (fun B : Z ↦ σ (π₀ B)) V :=
    hσ.comp hπ.continuousOn fun _ h ↦ h
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd).matrix_conjTranspose
  have hPair : ContinuousOn (fun B : Z ↦ (B,σ (π₀ B))) V :=
    continuousOn_id.prodMk hσπ
  have hi : IsInducing (Subtype.val : G → Matrix ι ι ℂ) := IsInducing.subtypeVal
  apply (hi.continuousOn_iff (f := actualRowPrincipalPhase w) (s := V)).mpr
  exact (hF.comp_continuousOn' hPair).congr fun B hB ↦ actualRowPrincipalPhase_val w B hB

/-- The genuine inverse is C∞ on the whole native base-open times
the whole native stock unitary group. -/
theorem actualRowPrincipalReconstruct_smooth (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn (ModelWithCorners.prod IQ IN) IM ∞ (actualRowPrincipalReconstruct w)
      (actualRowPrincipalBase w ×ˢ (univ : Set G)) := by
  have hσ : ContMDiffOn (ModelWithCorners.prod IQ IN) IM ∞
      (fun p : Q × G ↦ actualRowQuotientLocalSection w p.1)
      (actualRowPrincipalBase w ×ˢ (univ : Set G)) :=
    (actualRowQuotientLocalSection_smooth w).comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.1
  exact actualUnitaryRowMultiply_smooth.comp_contMDiffOn (contMDiff_snd.contMDiffOn.prodMk hσ)

/-- Stock local trivialization on the unchanged original total and
base topologies, with the entire original group as fiber coordinate. -/
def actualRowPrincipalTrivialization (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    Trivialization G π₀ where
  toFun := actualRowPrincipalEval w
  invFun := actualRowPrincipalReconstruct w
  source := actualRowPrincipalSource w
  target := actualRowPrincipalBase w ×ˢ univ
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' p h := by
    change π₀ (actualRowPrincipalReconstruct w p) ∈ actualRowPrincipalBase w
    rw [actualRowPrincipalReconstruct_project w p h.1]
    exact h.1
  left_inv' := actualRowPrincipalReconstruct_leftInv w
  right_inv' p h := actualRowPrincipalReconstruct_rightInv w p h.1
  open_source := (actualRowQuotientFixedChart w).open_source.preimage
    (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).continuous
  open_target := (actualRowQuotientFixedChart w).open_source.prod isOpen_univ
  continuousOn_toFun :=
    (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).continuous.continuousOn.prodMk
      (actualRowPrincipalPhase_continuousOn w)
  continuousOn_invFun := (actualRowPrincipalReconstruct_smooth w).continuousOn
  baseSet := actualRowPrincipalBase w
  open_baseSet := (actualRowQuotientFixedChart w).open_source
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem actualRowPrincipalTrivialization_equivariant (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (B : Z) (hB : B ∈ actualRowPrincipalSource w) (g : G) :
    actualRowPrincipalTrivialization w (actualUnitaryRowMultiply g B) =
      (π₀ B,g * (actualRowPrincipalTrivialization w B).2) :=
  Prod.ext (actualRowPrincipalProject_mul g B) (actualRowPrincipalPhase_equivariant w B hB g)

#print axioms actualRowPrincipalProject_mul
#print axioms actualRowPrincipalPhase_val
#print axioms actualRowPrincipalPhase_recovers
#print axioms actualRowPrincipalPhase_equivariant
#print axioms actualRowPrincipalReconstruct_project
#print axioms actualRowPrincipalReconstruct_leftInv
#print axioms actualRowPrincipalReconstruct_rightInv
#print axioms actualRowPrincipalPhase_continuousOn
#print axioms actualRowPrincipalReconstruct_smooth
#print axioms actualRowPrincipalTrivialization
#print axioms actualRowPrincipalTrivialization_equivariant
end CannasHarness.Smooth.HW20ActualRowPrincipalProduct
