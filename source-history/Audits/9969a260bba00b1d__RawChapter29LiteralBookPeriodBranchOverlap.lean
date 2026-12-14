import CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace RawChapter29LiteralBookPeriodBranchOverlap

open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodBranchOverlap
open CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "V₁" => literalBookPeriodCubeTarget normal bound rows q B idx hi hr ha hc
local notation "V₂" => literalBookPeriodCubeTarget normal bound rows q D idx' hi' hr' ha' hc'
local notation "C₁" => literalBookPeriodSmallCube normal bound rows q B idx hi hr ha hc
local notation "C₂" => literalBookPeriodSmallCube normal bound rows q D idx' hi' hr' ha' hc'
local notation "E₁" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "E₂" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q D idx' hi' hr' ha' hc'
local notation "O" => literalBookPeriodBranchOverlap normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "A" => literalBookRealMarkTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "T" => literalBookMarkQuotientTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

local notation "L" => literalBookPeriodOverlapLiftLeft normal bound rows q B idx hi hr ha hc
  D idx' hi' hr' ha' hc'
local notation "R" => literalBookPeriodOverlapLiftRight normal bound rows q B idx hi hr ha hc
  D idx' hi' hr' ha' hc'
local notation "δ" => literalBookPeriodOverlapShift normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

theorem raw_original_cube_images_share_the_literal_additive_quotient (a b : Qr) (r s : ℝ) :
    IsOpen ((ρ '' C₁ a r) ∩ (ρ '' C₂ b s)) :=
  literalBookPeriodBranchOverlap_open normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' a b r s

theorem raw_same_actual_phase_has_two_lifts_and_exact_signed_period (a b : Qr) (r s : ℝ)
    (h₁ : r < 1 / 4) (h₂ : s < 1 / 4) (v : O a b r s) :
    ρ (L a b r s h₁ v) = (v : Qt) ∧ ρ (R a b r s h₂ v) = (v : Qt) ∧ R a b r s h₂ v - L a b r s h₁ v = (δ a b r s h₁ h₂ v : Qr) :=
  ⟨literalBookPeriodOverlapLiftLeft_period normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' a b r s h₁ v,
    literalBookPeriodOverlapLiftRight_period normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' a b r s h₂ v,
    (literalBookPeriodOverlapShift_val normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' a b r s h₁ h₂ v).symm⟩

theorem raw_connected_piece_of_true_overlap_has_constant_exact_deck_shift (a b : Qr) (r s : ℝ)
    (h₁ : r < 1 / 4) (h₂ : s < 1 / 4)
    {P : Set (O a b r s)} (hp : IsPreconnected P) {u v : O a b r s} (hu : u ∈ P) (hv : v ∈ P) :
    IsLocallyConstant (δ a b r s h₁ h₂) ∧ δ a b r s h₁ h₂ u = δ a b r s h₁ h₂ v :=
  ⟨literalBookPeriodOverlapShift_locallyConstant normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' a b r s h₁ h₂,
    literalBookPeriodOverlapShift_constant_of_preconnected normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' a b r s h₁ h₂ hp hu hv⟩

theorem raw_original_linear_forward_and_inverse_are_the_actual_integer_coordinates (z : J → ℤ) (v : J' → ℝ) :
    A (literalBookPeriodCast J z) = literalBookPeriodCast J' (T z) ∧
    ∀ j : J, (A).symm v j = ∑ j' : J', v j' * (B.repr (D (Sum.inr j')) (Sum.inr j) : ℝ) :=
  ⟨literalBookRealMarkTransition_cast normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' z,
    literalBookRealMarkTransition_inverse_matrix normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' v⟩

theorem raw_two_real_marks_overlap_with_actual_locally_integer_affine_matrix (a b : Qr) (r s : ℝ)
    (h₁ : r < 1 / 4) (h₂ : s < 1 / 4) (v : O a b r s) :
    ∃ P : Set Qt, IsOpen P ∧ (v : Qt) ∈ P ∧ P ⊆ V₁ a r ∩ V₂ b s ∧
      ∃! z : J' → ℤ, ∀ w : O a b r s, (w : Qt) ∈ P → ∀ j' : J',
        E₂ (R a b r s h₂ w) j' = (∑ j : J, (E₁ (L a b r s h₁ w)) j * (D.repr (B (Sum.inr j)) (Sum.inr j') : ℝ)) + (z j' : ℝ) := by
  obtain ⟨P,hP,hv,hsub,z,hz,huniq⟩ :=
    literalBookPeriodMarkedAffineOverlap_ambient_open normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' a b r s h₁ h₂ v
  refine ⟨P,hP,hv,hsub,z,?_,?_⟩
  · intro w hw j'
    have e := congrFun (hz w hw) j'
    change E₂ (R a b r s h₂ w) j' = A (E₁ (L a b r s h₁ w)) j' + (z j' : ℝ) at e
    rw [literalBookRealMarkTransition_matrix] at e
    exact e
  · intro u hu
    apply huniq
    intro w hw
    funext j'
    change E₂ (R a b r s h₂ w) j' = A (E₁ (L a b r s h₁ w)) j' + (u j' : ℝ)
    rw [literalBookRealMarkTransition_matrix]
    exact hu w hw j'

/-- The two branches are allowed to differ. Translating the actual
center by the grid vector with every coordinate 1 yields shift +1. -/
theorem raw_translated_center_gives_actual_nonzero_period_not_zero (a₀ : Qr) (j : J) :
    ∃ d : Dρ, E₁ (d : Qr) j = 1 ∧ V₁ (a₀ + (d : Qr)) (1/8) = V₁ a₀ (1/8) ∧
      ∃ v : literalBookPeriodBranchOverlap normal bound rows q B idx hi hr ha hc
        B idx hi hr ha hc a₀ (a₀ + (d : Qr)) (1/8) (1/8), (v : Qt) = ρ a₀ ∧
        ∃ h₀ : (1/8 : ℝ) < 1/4,
          literalBookPeriodOverlapShift normal bound rows q B idx hi hr ha hc
            B idx hi hr ha hc a₀ (a₀ + (d : Qr)) (1/8) (1/8) h₀ h₀ v = d ∧
          literalBookPeriodOverlapIntegerShift normal bound rows q B idx hi hr ha hc
            B idx hi hr ha hc a₀ (a₀ + (d : Qr)) (1/8) (1/8) h₀ h₀ v j = 1 := by
  have h : (fun _ : J => (1 : ℝ)) ∈ range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) :=
    ⟨fun _ => (1 : ℤ),funext fun _ => Int.cast_one⟩
  rw [← literalBookAdditivePeriodKernel_actual_coordinate_image normal bound rows q B idx hi hr ha hc] at h
  obtain ⟨d,hd,hdj⟩ := h
  let e : Dρ := ⟨d,hd⟩
  have hj : E₁ (e : Qr) j = 1 := congrFun hdj j
  have he := literalBookPeriodCubeTarget_at_period_translate normal bound rows q B idx hi hr ha hc a₀ (1/8) e
  have hp : (0 : ℝ) < 1/8 := by norm_num
  have hv := literalBookPeriodCubeTarget_center_mem normal bound rows q B idx hi hr ha hc a₀ hp
  have hw : ρ a₀ ∈ V₁ (a₀ + (e : Qr)) (1/8) := by
    rw [he]
    exact hv
  let v : literalBookPeriodBranchOverlap normal bound rows q B idx hi hr ha hc
      B idx hi hr ha hc a₀ (a₀ + (e : Qr)) (1/8) (1/8) := ⟨ρ a₀,hv,hw⟩
  have hs : (1/8 : ℝ) < 1/4 := by norm_num
  have hd₀ := literalBookPeriodOverlapShift_at_period_translate normal bound rows q B idx hi hr ha hc a₀ hs e v
  refine ⟨e,hj,he,v,rfl,hs,hd₀,?_⟩
  have hz := literalBookPeriodOverlapIntegerShift_cast normal bound rows q B idx hi hr ha hc
    B idx hi hr ha hc a₀ (a₀ + (e : Qr)) (1/8) (1/8) hs hs v
  rw [hd₀] at hz
  have hj' := congrFun hz j
  change ((literalBookPeriodOverlapIntegerShift normal bound rows q B idx hi hr ha hc
    B idx hi hr ha hc a₀ (a₀ + (e : Qr)) (1/8) (1/8) hs hs v j : ℤ) : ℝ) = E₁ (e : Qr) j at hj'
  exact Int.cast_inj.mp (hj'.trans (hj.trans (Int.cast_one : ((1 : ℤ) : ℝ) = 1).symm))

#print axioms raw_original_cube_images_share_the_literal_additive_quotient
#print axioms raw_same_actual_phase_has_two_lifts_and_exact_signed_period
#print axioms raw_connected_piece_of_true_overlap_has_constant_exact_deck_shift
#print axioms raw_original_linear_forward_and_inverse_are_the_actual_integer_coordinates
#print axioms raw_two_real_marks_overlap_with_actual_locally_integer_affine_matrix
#print axioms raw_translated_center_gives_actual_nonzero_period_not_zero
end RawChapter29LiteralBookPeriodBranchOverlap
