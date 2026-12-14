import CannasHarness.Chapter29LiteralBookPeriodBranchOverlap
import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1150000
noncomputable section

open Set Function Topology
open scoped Manifold
namespace CannasHarness.Chapter29LiteralBookAdditiveCubeCharts

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodCubeCover
open CannasHarness.Chapter29LiteralBookPeriodBranchOverlap

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover
local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover
local notation "r₀" => ((1 / 8 : ℝ))
local notation "F₀" => literalBookCenteredPeriodBranch normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookNativeCubeRadius_pos : (0 : ℝ) < r₀ := by norm_num
theorem literalBookNativeCubeRadius_small : r₀ < (1 / 4 : ℝ) := by norm_num

/-- The target box is the image of the literal centered real cube
under the same original fixed complement isomorphism. -/
def literalBookNativeCubeBox (a : Qr) : Set E :=
  (EH : Qr → E) '' C a r₀

local notation "X" => literalBookNativeCubeBox normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookNativeCubeBox_literal (a : Qr) (v : E) :
    v ∈ X a ↔ ∀ j : J, v j ∈ Ioo (EH a j - r₀) (EH a j + r₀) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (literalBookPeriodSmallCube_coord_iff normal bound rows q B idx hIdx hRow hActive hCover a u r₀).mp hu
  · intro hv
    refine ⟨(EH).symm v,?_,(EH).apply_symm_apply v⟩
    apply (literalBookPeriodSmallCube_coord_iff normal bound rows q B idx hIdx hRow hActive hCover a ((EH).symm v) r₀).mpr
    rw [(EH).apply_symm_apply]
    exact hv

theorem literalBookNativeCubeBox_open (a : Qr) : IsOpen (X a) :=
  (EH).toHomeomorph.isOpenMap _
    (literalBookPeriodSmallCube_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r₀)

theorem literalBookNativeCubeBox_center (a : Qr) : EH a ∈ X a :=
  ⟨a,literalBookPeriodSmallCube_center_mem normal bound rows q B idx hIdx hRow hActive hCover a
    literalBookNativeCubeRadius_pos,rfl⟩

/-- Actual homeomorphism between original open phase image and its
real complement coordinate box. Uses the existing centered lift. -/
def literalBookNativeCubeWindowHomeomorph (a : Qr) : V a r₀ ≃ₜ X a :=
  (literalBookPeriodCubeHomeomorph normal bound rows q B idx hIdx hRow hActive hCover a
    literalBookNativeCubeRadius_small).symm.trans ((EH).toHomeomorph.image (C a r₀))

local notation "H" => literalBookNativeCubeWindowHomeomorph normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookNativeCubeWindowHomeomorph_apply (a : Qr) (v : V a r₀) :
    (H a v : E) = EH (F₀ a literalBookNativeCubeRadius_small v) := rfl

theorem literalBookNativeCubeWindowHomeomorph_symm_apply (a : Qr) (z : X a) :
    ((H a).symm z : Qt) = ρ ((EH).symm (z : E)) :=
  literalBookPeriodCubeHomeomorph_apply normal bound rows q B idx hIdx hRow hActive hCover a
    literalBookNativeCubeRadius_small (((EH).toHomeomorph.image (C a r₀)).symm z)

private def phaseOpen (a : Qr) : TopologicalSpace.Opens Qt :=
  ⟨V a r₀,literalBookPeriodCubeTarget_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r₀⟩

private def coordinateOpen (a : Qr) : TopologicalSpace.Opens E :=
  ⟨X a,literalBookNativeCubeBox_open normal bound rows q B idx hIdx hRow hActive hCover a⟩

local notation "OQ" => phaseOpen normal bound rows q B idx hIdx hRow hActive hCover
local notation "OE" => coordinateOpen normal bound rows q B idx hIdx hRow hActive hCover

private def phaseInclusion (a : Qr) : OpenPartialHomeomorph (OQ a) Qt :=
  (OQ a).openPartialHomeomorphSubtypeCoe
    ⟨⟨ρ a,literalBookPeriodCubeTarget_center_mem normal bound rows q B idx hIdx hRow hActive hCover a
      literalBookNativeCubeRadius_pos⟩⟩

private def coordinateInclusion (a : Qr) : OpenPartialHomeomorph (OE a) E :=
  (OE a).openPartialHomeomorphSubtypeCoe
    ⟨⟨EH a,literalBookNativeCubeBox_center normal bound rows q B idx hIdx hRow hActive hCover a⟩⟩

local notation "jQ" => phaseInclusion normal bound rows q B idx hIdx hRow hActive hCover
local notation "jE" => coordinateInclusion normal bound rows q B idx hIdx hRow hActive hCover

/-- A genuine Mathlib open partial homeomorphism on the unchanged
additive quotient. The subtype inclusions are stock; only the middle
homeomorphism uses the actual centered inverse from this book model. -/
def literalBookAdditiveCubeChart (a : Qr) : OpenPartialHomeomorph Qt E :=
  ((jQ a).symm.transHomeomorph (H a)).trans' (jE a) (by
    change (H a).symm ⁻¹' (jQ a).source = (jE a).source
    rfl)

local notation "e" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditiveCubeChart_source (a : Qr) : (e a).source = V a r₀ := by
  change (jQ a).target = V a r₀
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

theorem literalBookAdditiveCubeChart_target (a : Qr) : (e a).target = X a := by
  change (jE a).target = X a
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

theorem literalBookAdditiveCubeChart_apply (a : Qr) (v : V a r₀) :
    e a (v : Qt) = EH (F₀ a literalBookNativeCubeRadius_small v) := by
  have hv : (jQ a).symm (v : Qt) = v := (jQ a).left_inv (show v ∈ (univ : Set (V a r₀)) from trivial)
  change (jE a) (H a ((jQ a).symm (v : Qt))) = _
  rw [hv]
  exact literalBookNativeCubeWindowHomeomorph_apply normal bound rows q B idx hIdx hRow hActive hCover a v

theorem literalBookAdditiveCubeChart_symm_apply (a : Qr) (z : X a) :
    (e a).symm (z : E) = ρ ((EH).symm (z : E)) := by
  have hz : (jE a).symm (z : E) = z := (jE a).left_inv (show z ∈ (univ : Set (X a)) from trivial)
  change (jQ a) ((H a).symm ((jE a).symm (z : E))) = _
  rw [hz]
  exact literalBookNativeCubeWindowHomeomorph_symm_apply normal bound rows q B idx hIdx hRow hActive hCover a z

theorem literalBookAdditiveCubeChart_center_mem (a : Qr) : ρ a ∈ (e a).source := by
  rw [literalBookAdditiveCubeChart_source]
  exact literalBookPeriodCubeTarget_center_mem normal bound rows q B idx hIdx hRow hActive hCover a
    literalBookNativeCubeRadius_pos

/-- On its original center sheet the chart reads the actual original
complement coordinate, rather than a coordinate of a chosen alternative lift. -/
theorem literalBookAdditiveCubeChart_on_original_sheet (a : Qr) (x : C a r₀) :
    e a (ρ (x : Qr)) = EH (x : Qr) := by
  let v : V a r₀ := ⟨ρ (x : Qr),⟨(x : Qr),x.property,rfl⟩⟩
  let T := literalBookPeriodCubeHomeomorph normal bound rows q B idx hIdx hRow hActive hCover a
    literalBookNativeCubeRadius_small
  have h : T x = v := Subtype.ext
    (literalBookPeriodCubeHomeomorph_apply normal bound rows q B idx hIdx hRow hActive hCover a
      literalBookNativeCubeRadius_small x)
  have hchart := literalBookAdditiveCubeChart_apply normal bound rows q B idx hIdx hRow hActive hCover a v
  change e a (ρ (x : Qr)) = EH ((T.symm v : C a r₀) : Qr) at hchart
  rw [← h,T.symm_apply_apply] at hchart
  exact hchart

#print axioms literalBookNativeCubeBox_literal
#print axioms literalBookNativeCubeBox_open
#print axioms literalBookNativeCubeWindowHomeomorph_apply
#print axioms literalBookNativeCubeWindowHomeomorph_symm_apply
#print axioms literalBookAdditiveCubeChart_source
#print axioms literalBookAdditiveCubeChart_target
#print axioms literalBookAdditiveCubeChart_apply
#print axioms literalBookAdditiveCubeChart_symm_apply
#print axioms literalBookAdditiveCubeChart_center_mem
#print axioms literalBookAdditiveCubeChart_on_original_sheet
end CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
