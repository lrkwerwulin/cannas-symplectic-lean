import CannasHarness.Chapter29LiteralBookPeriodCubeCover
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookPeriodBranchOverlap

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodCubeCover
open CannasHarness.Chapter29LiteralBookPeriodCubeSheets

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "V₁" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover
local notation "E₁" => literalBookPeriodCubeHomeomorph normal bound rows q B idx hIdx hRow hActive hCover

/-- The already constructed inverse at the center sheet, now read
as a point of the original real quotient instead of its cube subtype. -/
def literalBookCenteredPeriodBranch (a : Qr) {r : ℝ} (hr : r < 1 / 4) (v : V₁ a r) : Qr :=
  ((E₁ a hr).symm v : Qr)

local notation "F₁" => literalBookCenteredPeriodBranch normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookCenteredPeriodBranch_continuous (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    Continuous (F₁ a hr) :=
  continuous_subtype_val.comp (E₁ a hr).symm.continuous

theorem literalBookCenteredPeriodBranch_period (a : Qr) {r : ℝ} (hr : r < 1 / 4) (v : V₁ a r) :
    ρ (F₁ a hr v) = (v : Qt) :=
  (literalBookPeriodCubeHomeomorph_apply normal bound rows q B idx hIdx hRow hActive hCover a hr
    ((E₁ a hr).symm v)).symm.trans (congrArg Subtype.val ((E₁ a hr).apply_symm_apply v))

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hIdx' : ∀ i, idx' i ∈ rows)
  (hRow' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (hActive' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hCover' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "V₂" => literalBookPeriodCubeTarget normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "F₂" => literalBookCenteredPeriodBranch normal bound rows q D idx' hIdx' hRow' hActive' hCover'

/-- The intersection lies in the original additive quotient. Both
sets are actual period images of the respective marked cubes. -/
def literalBookPeriodBranchOverlap (a b : Qr) (r s : ℝ) : Set Qt :=
  V₁ a r ∩ V₂ b s

local notation "O" => literalBookPeriodBranchOverlap normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

theorem literalBookPeriodBranchOverlap_open (a b : Qr) (r s : ℝ) : IsOpen (O a b r s) :=
  (literalBookPeriodCubeTarget_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r).inter
    (literalBookPeriodCubeTarget_isOpen normal bound rows q D idx' hIdx' hRow' hActive' hCover' b s)

/-- Actual left inverse branch at a point common to the two real images. -/
def literalBookPeriodOverlapLiftLeft (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) (v : O a b r s) : Qr :=
  F₁ a hr ⟨(v : Qt),v.property.1⟩

/-- Actual right inverse branch on exactly the same overlap. -/
def literalBookPeriodOverlapLiftRight (a b : Qr) (r s : ℝ) (hs : s < 1 / 4) (v : O a b r s) : Qr :=
  F₂ b hs ⟨(v : Qt),v.property.2⟩

local notation "L" => literalBookPeriodOverlapLiftLeft normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'
local notation "R" => literalBookPeriodOverlapLiftRight normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

theorem literalBookPeriodOverlapLiftLeft_continuous (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) :
    Continuous (L a b r s hr) :=
  (literalBookCenteredPeriodBranch_continuous normal bound rows q B idx hIdx hRow hActive hCover a hr).comp
    ((continuous_subtype_val : Continuous ((↑) : O a b r s → Qt)).subtype_mk (fun v => v.property.1))

theorem literalBookPeriodOverlapLiftRight_continuous (a b : Qr) (r s : ℝ) (hs : s < 1 / 4) :
    Continuous (R a b r s hs) :=
  (literalBookCenteredPeriodBranch_continuous normal bound rows q D idx' hIdx' hRow' hActive' hCover' b hs).comp
    ((continuous_subtype_val : Continuous ((↑) : O a b r s → Qt)).subtype_mk (fun v => v.property.2))

theorem literalBookPeriodOverlapLiftLeft_period (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) (v : O a b r s) :
    ρ (L a b r s hr v) = (v : Qt) :=
  literalBookCenteredPeriodBranch_period normal bound rows q B idx hIdx hRow hActive hCover a hr
    ⟨(v : Qt),v.property.1⟩

theorem literalBookPeriodOverlapLiftRight_period (a b : Qr) (r s : ℝ) (hs : s < 1 / 4) (v : O a b r s) :
    ρ (R a b r s hs v) = (v : Qt) :=
  literalBookCenteredPeriodBranch_period normal bound rows q D idx' hIdx' hRow' hActive' hCover' b hs
    ⟨(v : Qt),v.property.2⟩

/-- Signed right-minus-left shift of these actual branches, in the
subtype of the exact unchanged kernel. It is determined pointwise. -/
def literalBookPeriodOverlapShift (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) (hs : s < 1 / 4)
    (v : O a b r s) : Dρ :=
  ⟨R a b r s hs v - L a b r s hr v, by
    change ρ (R a b r s hs v - L a b r s hr v) = 0
    rw [map_sub,literalBookPeriodOverlapLiftRight_period,literalBookPeriodOverlapLiftLeft_period,sub_self]⟩

local notation "δ" => literalBookPeriodOverlapShift normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

theorem literalBookPeriodOverlapShift_val (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) (hs : s < 1 / 4)
    (v : O a b r s) :
    (δ a b r s hr hs v : Qr) = R a b r s hs v - L a b r s hr v := rfl

theorem literalBookPeriodOverlapLiftRight_eq_left_add_shift (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) (v : O a b r s) :
    R a b r s hs v = L a b r s hr v + (δ a b r s hr hs v : Qr) := by
  change R a b r s hs v = L a b r s hr v + (R a b r s hs v - L a b r s hr v)
  rw [add_comm (L a b r s hr v),sub_add_cancel]

theorem literalBookPeriodOverlapShift_continuous (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) : Continuous (δ a b r s hr hs) :=
  ((literalBookPeriodOverlapLiftRight_continuous normal bound rows q B idx hIdx hRow hActive hCover
    D idx' hIdx' hRow' hActive' hCover' a b r s hs).sub
    (literalBookPeriodOverlapLiftLeft_continuous normal bound rows q B idx hIdx hRow hActive hCover
      D idx' hIdx' hRow' hActive' hCover' a b r s hr)).subtype_mk _

theorem literalBookPeriodOverlapShift_locallyConstant (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) : IsLocallyConstant (δ a b r s hr hs) := by
  letI : DiscreteTopology Dρ :=
    (literalBookAdditivePeriodKernel_closed_discrete normal bound rows q B idx hIdx hRow hActive hCover).2
  exact (IsLocallyConstant.iff_continuous (δ a b r s hr hs)).mpr
    (literalBookPeriodOverlapShift_continuous normal bound rows q B idx hIdx hRow hActive hCover
      D idx' hIdx' hRow' hActive' hCover' a b r s hr hs)

/-- The constancy patch is open in the actual ambient target,
not just open in an unevaluated abstract parameter space. -/
theorem literalBookPeriodOverlapShift_ambient_open (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) (v : O a b r s) :
    ∃ O' : Set Qt, IsOpen O' ∧ (v : Qt) ∈ O' ∧ O' ⊆ O a b r s ∧
      ∀ w : O a b r s, (w : Qt) ∈ O' → δ a b r s hr hs w = δ a b r s hr hs v := by
  obtain ⟨P,hP,hv,hEq⟩ :=
    (literalBookPeriodOverlapShift_locallyConstant normal bound rows q B idx hIdx hRow hActive hCover
      D idx' hIdx' hRow' hActive' hCover' a b r s hr hs).exists_open v
  have ho := literalBookPeriodBranchOverlap_open normal bound rows q B idx hIdx hRow hActive hCover
    D idx' hIdx' hRow' hActive' hCover' a b r s
  refine ⟨((↑) : O a b r s → Qt) '' P,ho.isOpenMap_subtype_val P hP,⟨v,hv,rfl⟩,?_,?_⟩
  · rintro z ⟨w,_,rfl⟩
    exact w.property
  · rintro w ⟨z,hz,hzw⟩
    have h : z = w := Subtype.ext hzw
    exact h ▸ hEq z hz

theorem literalBookPeriodOverlapShift_constant_of_preconnected (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) {P : Set (O a b r s)}
    (hP : IsPreconnected P) {v w : O a b r s} (hv : v ∈ P) (hw : w ∈ P) :
    δ a b r s hr hs v = δ a b r s hr hs w :=
  (literalBookPeriodOverlapShift_locallyConstant normal bound rows q B idx hIdx hRow hActive hCover
    D idx' hIdx' hRow' hActive' hCover' a b r s hr hs).apply_eq_of_isPreconnected hP hv hw

/-- Translation of the center by an actual period gives literally
the same open target for the same mark, with no need for arbitrary lifts. -/
theorem literalBookPeriodCubeTarget_at_period_translate (a₀ : Qr) (r₀ : ℝ) (d : Dρ) :
    V₁ (a₀ + (d : Qr)) r₀ = V₁ a₀ r₀ := by
  let S := literalBookPeriodCubeSheet normal bound rows q B idx hIdx hRow hActive hCover a₀ r₀ d
  have he := literalBookPeriodCubeSheet_at_translated_center normal bound rows q B idx hIdx hRow hActive hCover a₀ r₀ d
  change ρ '' literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover (a₀ + (d : Qr)) r₀ = V₁ a₀ r₀
  rw [← he]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact literalBookPeriodCubeSheet_mapsTo normal bound rows q B idx hIdx hRow hActive hCover a₀ r₀ d hx
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x + (d : Qr),show x + (d : Qr) ∈ S from ⟨x,hx,rfl⟩,
      literalBookPeriodization_add_actual_period normal bound rows q x d⟩

/-- The sign is calibrated on honest overlaps: moving the second
center by d changes its centered inverse branch by exactly +d. -/
theorem literalBookPeriodOverlapShift_at_period_translate (a₀ : Qr) {r₀ : ℝ} (h₀ : r₀ < 1 / 4)
    (d : Dρ)
    (v : literalBookPeriodBranchOverlap normal bound rows q B idx hIdx hRow hActive hCover
      B idx hIdx hRow hActive hCover a₀ (a₀ + (d : Qr)) r₀ r₀) :
    literalBookPeriodOverlapShift normal bound rows q B idx hIdx hRow hActive hCover
      B idx hIdx hRow hActive hCover a₀ (a₀ + (d : Qr)) r₀ r₀ h₀ h₀ v = d := by
  let u := (E₁ a₀ h₀).symm ⟨(v : Qt),v.property.1⟩
  let w := (E₁ (a₀ + (d : Qr)) h₀).symm ⟨(v : Qt),v.property.2⟩
  have hu : (u : Qr) + (d : Qr) ∈
      literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover (a₀ + (d : Qr)) r₀ := by
    rw [← literalBookPeriodCubeSheet_at_translated_center normal bound rows q B idx hIdx hRow hActive hCover a₀ r₀ d]
    exact ⟨(u : Qr),u.property,rfl⟩
  have hv₁ : ρ (u : Qr) = (v : Qt) :=
    literalBookCenteredPeriodBranch_period normal bound rows q B idx hIdx hRow hActive hCover a₀ h₀
      ⟨(v : Qt),v.property.1⟩
  have hv₂ : ρ (w : Qr) = (v : Qt) :=
    literalBookCenteredPeriodBranch_period normal bound rows q B idx hIdx hRow hActive hCover
      (a₀ + (d : Qr)) h₀ ⟨(v : Qt),v.property.2⟩
  have e : (w : Qr) = (u : Qr) + (d : Qr) :=
    literalBookPeriodSmallCube_injOn normal bound rows q B idx hIdx hRow hActive hCover _ h₀ w.property hu
      (by rw [literalBookPeriodization_add_actual_period,hv₁,hv₂])
  apply Subtype.ext
  change (w : Qr) - (u : Qr) = (d : Qr)
  rw [e,add_comm (u : Qr),add_sub_cancel_right]

#print axioms literalBookCenteredPeriodBranch_continuous
#print axioms literalBookCenteredPeriodBranch_period
#print axioms literalBookPeriodBranchOverlap_open
#print axioms literalBookPeriodOverlapLiftLeft_period
#print axioms literalBookPeriodOverlapLiftRight_period
#print axioms literalBookPeriodOverlapShift_val
#print axioms literalBookPeriodOverlapLiftRight_eq_left_add_shift
#print axioms literalBookPeriodOverlapShift_continuous
#print axioms literalBookPeriodOverlapShift_locallyConstant
#print axioms literalBookPeriodOverlapShift_ambient_open
#print axioms literalBookPeriodOverlapShift_constant_of_preconnected
#print axioms literalBookPeriodCubeTarget_at_period_translate
#print axioms literalBookPeriodOverlapShift_at_period_translate
end CannasHarness.Chapter29LiteralBookPeriodBranchOverlap
