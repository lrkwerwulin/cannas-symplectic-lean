import CannasHarness.Chapter29LiteralBookPeriodBranchOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap

open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditivePeriodKernel
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodBranchOverlap

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "ιZ" => literalBookIntegralFaceIntoReal normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hIdx' : ∀ i, idx' i ∈ rows)
  (hRow' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (hActive' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hCover' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "E₁" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "E₂" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "Z₁" => literalBookMarkQuotientEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "Z₂" => literalBookMarkQuotientEquiv normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "T" => literalBookMarkQuotientTransition normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'
local notation "c₁" => literalBookPeriodCast J
local notation "c₂" => literalBookPeriodCast J'

/-- This change of real coordinates factors through the actual
fixed quotient Qr, so it does not choose a substitute complement. -/
def literalBookRealMarkTransition : (J → ℝ) ≃L[ℝ] (J' → ℝ) :=
  (E₁).symm.trans (E₂)

local notation "A" => literalBookRealMarkTransition normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

theorem literalBookRealMarkTransition_on_original (x : Qr) : A (E₁ x) = E₂ x := by
  change E₂ ((E₁).symm (E₁ x)) = E₂ x
  rw [(E₁).symm_apply_apply]

/-- The real linear change is calibrated on the actual embedded
periods by the old integral quotient equivalence, not by a
separately supplied integer matrix. -/
theorem literalBookRealMarkTransition_cast (z : J → ℤ) :
    A (c₁ z) = c₂ (T z) := by
  let u := (Z₁).symm z
  have e₁ : E₁ (ιZ u) = c₁ z :=
    (literalBookRealQuotientComplementEquiv_integral normal bound rows q B idx hIdx hRow hActive hCover u).trans
      (congrArg c₁ ((Z₁).apply_symm_apply z))
  calc
    A (c₁ z) = A (E₁ (ιZ u)) := congrArg A e₁.symm
    _ = E₂ (ιZ u) :=
      literalBookRealMarkTransition_on_original normal bound rows q B idx hIdx hRow hActive hCover
        D idx' hIdx' hRow' hActive' hCover' (ιZ u)
    _ = c₂ (T z) :=
      literalBookRealQuotientComplementEquiv_integral normal bound rows q D idx' hIdx' hRow' hActive' hCover' u

theorem literalBookRealMarkTransition_matrix (v : J → ℝ) (j' : J') :
    A v j' = ∑ j : J, v j * (D.repr (B (Sum.inr j)) (Sum.inr j') : ℝ) := by
  classical
  have hcol (j : J) : A (Pi.basisFun ℝ J j) j' = (D.repr (B (Sum.inr j)) (Sum.inr j') : ℝ) := by
    have hz : c₁ (Pi.single j (1 : ℤ)) = Pi.basisFun ℝ J j := by
      rw [Pi.basisFun_apply]
      funext k
      change (((Pi.single j (1 : ℤ) : J → ℤ) k) : ℝ) = (Pi.single j (1 : ℝ) : J → ℝ) k
      by_cases h : k = j <;> simp [h]
    rw [← hz,literalBookRealMarkTransition_cast]
    change ((T (Pi.single j (1 : ℤ)) j' : ℤ) : ℝ) = _
    rw [literalBookMarkQuotientTransition_integer_matrix]
    simp [Pi.single_apply,ite_mul]
  have hv : (∑ j : J, v j • Pi.basisFun ℝ J j) = v := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ J).sum_repr v
  calc
    A v j' = A (∑ j : J, v j • Pi.basisFun ℝ J j) j' := congrArg (fun x => A x j') hv.symm
    _ = ∑ j : J, v j * A (Pi.basisFun ℝ J j) j' := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    _ = _ := Finset.sum_congr rfl (fun j _ => congrArg (v j * ·) (hcol j))

theorem literalBookRealMarkTransition_inverse_matrix (v : J' → ℝ) (j : J) :
    (A).symm v j = ∑ j' : J', v j' * (B.repr (D (Sum.inr j')) (Sum.inr j) : ℝ) :=
  literalBookRealMarkTransition_matrix normal bound rows q D idx' hIdx' hRow' hActive' hCover'
    B idx hIdx hRow hActive hCover v j

local notation "O" => literalBookPeriodBranchOverlap normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'
local notation "EZ₂" => literalBookAdditivePeriodKernelEquiv normal bound rows q D idx' hIdx' hRow' hActive' hCover'

local notation "L" => literalBookPeriodOverlapLiftLeft normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'
local notation "R" => literalBookPeriodOverlapLiftRight normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'
local notation "δ" => literalBookPeriodOverlapShift normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

/-- The translation coefficient is read in the second complement
from the very same embedded period, via its actual integral class. -/
def literalBookPeriodOverlapIntegerShift (a b : Qr) (r s : ℝ) (hr : r < 1 / 4) (hs : s < 1 / 4)
    (v : O a b r s) : J' → ℤ :=
  Z₂ ((EZ₂).symm (δ a b r s hr hs v))

local notation "γ" => literalBookPeriodOverlapIntegerShift normal bound rows q B idx hIdx hRow hActive hCover
  D idx' hIdx' hRow' hActive' hCover'

theorem literalBookPeriodOverlapIntegerShift_cast (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) (v : O a b r s) :
    c₂ (γ a b r s hr hs v) = E₂ (δ a b r s hr hs v : Qr) := by
  let z := (EZ₂).symm (δ a b r s hr hs v)
  have he := literalBookAdditivePeriodKernelEquiv_actual_value normal bound rows q D idx' hIdx' hRow' hActive' hCover' z
  change (EZ₂ ((EZ₂).symm (δ a b r s hr hs v))).val = ιZ z at he
  rw [(EZ₂).apply_symm_apply] at he
  calc
    c₂ (γ a b r s hr hs v) = E₂ (ιZ z) :=
      (literalBookRealQuotientComplementEquiv_integral normal bound rows q D idx' hIdx' hRow' hActive' hCover' z).symm
    _ = E₂ (δ a b r s hr hs v : Qr) := congrArg E₂ he.symm

theorem literalBookPeriodOverlapIntegerShift_locallyConstant (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) : IsLocallyConstant (γ a b r s hr hs) :=
  (literalBookPeriodOverlapShift_locallyConstant normal bound rows q B idx hIdx hRow hActive hCover
    D idx' hIdx' hRow' hActive' hCover' a b r s hr hs).comp (fun d => Z₂ ((EZ₂).symm d))

theorem literalBookPeriodMarkedAffineOverlap_formula (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) (v : O a b r s) :
    E₂ (R a b r s hs v) = A (E₁ (L a b r s hr v)) + c₂ (γ a b r s hr hs v) := by
  calc
    E₂ (R a b r s hs v) = E₂ (L a b r s hr v + (δ a b r s hr hs v : Qr)) := congrArg E₂
      (literalBookPeriodOverlapLiftRight_eq_left_add_shift normal bound rows q B idx hIdx hRow hActive hCover
        D idx' hIdx' hRow' hActive' hCover' a b r s hr hs v)
    _ = E₂ (L a b r s hr v) + E₂ (δ a b r s hr hs v : Qr) := map_add E₂ _ _
    _ = A (E₁ (L a b r s hr v)) + c₂ (γ a b r s hr hs v) := by
      rw [literalBookRealMarkTransition_on_original,literalBookPeriodOverlapIntegerShift_cast]

/-- Each point of the actual common window has an ambient open
patch with one unique literal integer translation coefficient. -/
theorem literalBookPeriodMarkedAffineOverlap_ambient_open (a b : Qr) (r s : ℝ)
    (hr : r < 1 / 4) (hs : s < 1 / 4) (v : O a b r s) :
    ∃ O' : Set Qt, IsOpen O' ∧ (v : Qt) ∈ O' ∧ O' ⊆ O a b r s ∧
      ∃! z : J' → ℤ, ∀ w : O a b r s, (w : Qt) ∈ O' →
        E₂ (R a b r s hs w) = A (E₁ (L a b r s hr w)) + c₂ z := by
  obtain ⟨O',ho,hv,hsu,hd⟩ :=
    literalBookPeriodOverlapShift_ambient_open normal bound rows q B idx hIdx hRow hActive hCover
      D idx' hIdx' hRow' hActive' hCover' a b r s hr hs v
  have hh (w : O a b r s) (hw : (w : Qt) ∈ O') :
      E₂ (R a b r s hs w) = A (E₁ (L a b r s hr w)) + c₂ (γ a b r s hr hs v) := by
    rw [literalBookPeriodMarkedAffineOverlap_formula,literalBookPeriodOverlapIntegerShift_cast,hd w hw,
      ← literalBookPeriodOverlapIntegerShift_cast]
  refine ⟨O',ho,hv,hsu,γ a b r s hr hs v,hh,?_⟩
  intro z hz
  have e : c₂ z = c₂ (γ a b r s hr hs v) := add_left_cancel ((hz v hv).symm.trans (hh v hv))
  funext j
  have ej := congrFun e j
  change (z j : ℝ) = ((γ a b r s hr hs v j : ℤ) : ℝ) at ej
  exact Int.cast_inj.mp ej

#print axioms literalBookRealMarkTransition_on_original
#print axioms literalBookRealMarkTransition_cast
#print axioms literalBookRealMarkTransition_matrix
#print axioms literalBookRealMarkTransition_inverse_matrix
#print axioms literalBookPeriodOverlapIntegerShift_cast
#print axioms literalBookPeriodOverlapIntegerShift_locallyConstant
#print axioms literalBookPeriodMarkedAffineOverlap_formula
#print axioms literalBookPeriodMarkedAffineOverlap_ambient_open
end CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap
