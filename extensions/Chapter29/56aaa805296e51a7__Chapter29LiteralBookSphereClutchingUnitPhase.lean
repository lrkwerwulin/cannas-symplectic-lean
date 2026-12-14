import CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
import CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IPP" => ModelWithCorners.prod IP IP
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem bookUnitize_of_unit (u : BookUnitPhase) :
    bookUnitize u.val = u := by
  apply Subtype.ext
  change bookUnitizeValue u.val = u.val
  rw [bookUnitizeValue_of_ne (bookAuthorScope_phase_ne_zero u),bookPhase_norm]
  simp

theorem bookUnitizeValue_one : bookUnitizeValue (1 : ℂ) = 1 := by
  rw [bookUnitizeValue_of_ne one_ne_zero]
  simp

/-- This is the actual complex normalization on nonzero values, not
multiplicativity of a supplied abstract transition. -/
theorem bookUnitize_multiplicative {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bookUnitize (x*y) = bookGeometricPhaseProduct (bookUnitize x) (bookUnitize y) := by
  apply Subtype.ext
  change bookUnitizeValue (x*y) = bookUnitizeValue x * bookUnitizeValue y
  rw [bookUnitizeValue_of_ne (mul_ne_zero hx hy),bookUnitizeValue_of_ne hx,bookUnitizeValue_of_ne hy,
    norm_mul,Complex.ofReal_mul,div_mul_div_comm]

/-- Actual circle multiplication is smooth for the already verified
geometric phase atlas, without installing a new group model. -/
theorem bookNativeGeometricPhaseProduct_contMDiff :
    ContMDiff IPP IP ∞ (fun q : BookUnitPhase × BookUnitPhase => bookGeometricPhaseProduct q.1 q.2) := by
  let G := fun q : BookUnitPhase × BookUnitPhase => q.1.val * q.2.val
  have h₀ : ContMDiff IPP IC ∞ (fun q : BookUnitPhase × BookUnitPhase => q.1.val) :=
    bookNativeUnitPhase_val_contMDiff.comp contMDiff_fst
  have h₁ : ContMDiff IPP IC ∞ (fun q : BookUnitPhase × BookUnitPhase => q.2.val) :=
    bookNativeUnitPhase_val_contMDiff.comp contMDiff_snd
  have hm : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1*q.2) := contDiff_fst.mul contDiff_snd
  have hG : ContMDiff IPP IC ∞ G := hm.contMDiff.comp (h₀.prodMk_space h₁)
  have he : (fun q : BookUnitPhase × BookUnitPhase => bookGeometricPhaseProduct q.1 q.2) =
      bookUnitize ∘ G :=
    funext fun q => (bookUnitize_of_unit (bookGeometricPhaseProduct q.1 q.2)).symm
  rw [he]
  intro q
  exact (bookNativeUnitize_contMDiffAt (G q)
    (mul_ne_zero (bookAuthorScope_phase_ne_zero q.1) (bookAuthorScope_phase_ne_zero q.2))).comp q
      hG.contMDiffAt

#print axioms bookUnitize_of_unit
#print axioms bookUnitizeValue_one
#print axioms bookUnitize_multiplicative
#print axioms bookNativeGeometricPhaseProduct_contMDiff
end CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
