import CannasHarness.Chapter17ActualKahlerRealTypeEleven
import CannasHarness.Chapter14ActualAltDeterminantExpansion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Genuine full exterior power: antisymmetrization of the literal
product in paired slots, with the standard factor 2⁻ⁿ. The factor
cancels for individual decomposable two-forms by expanding pair flips. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1850000

noncomputable section
open Set Function Equiv
open scoped BigOperators

namespace CannasHarness.Ch16KahlerTop
open Chapter14ActualComplexification

abbrev KahlerPairSlots (n : ℕ) := Fin n × Bool
abbrev KahlerTopAlt (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :=
  ActualAlt (KahlerPairSlots n) W

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
local notation "Slots" => KahlerPairSlots n

def kahlerPairedProduct (B : Fin n → ActualMixedPairing W W) (v : Slots → W) : ℂ :=
  ∏ i, B i (v (i,false)) (v (i,true))

theorem kahlerPairedProduct_update [DecidableEq Slots] (B : Fin n → ActualMixedPairing W W)
    (v : Slots → W) (i : Fin n) (b : Bool) (x : W) :
    kahlerPairedProduct B (update v (i,b) x) =
      B i ((update v (i,b) x) (i,false)) ((update v (i,b) x) (i,true)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, B j (v (j,false)) (v (j,true)) := by
  unfold kahlerPairedProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [update_of_ne (show (j,false) ≠ (i,b) from fun hh => hji (congrArg Prod.fst hh)),
    update_of_ne (show (j,true) ≠ (i,b) from fun hh => hji (congrArg Prod.fst hh))]

def kahlerPairedTensor (B : Fin n → ActualMixedPairing W W) :
    MultilinearMap ℂ (fun _ : Slots => W) ℂ where
  toFun := kahlerPairedProduct B
  map_update_add' := by
    rintro _ v ⟨i,b⟩ x y
    simp only [kahlerPairedProduct_update]
    cases b <;> simp [Function.update,add_mul]
  map_update_smul' := by
    rintro _ v ⟨i,b⟩ c x
    simp only [kahlerPairedProduct_update]
    cases b <;> simp [Function.update,smul_eq_mul,mul_assoc]

theorem kahlerPairedTensor_apply (B : Fin n → ActualMixedPairing W W) (v : Slots → W) :
    kahlerPairedTensor B v = ∏ i, B i (v (i,false)) (v (i,true)) := rfl

def kahlerPairedWedgePower (n : ℕ) (B : ActualAltTwo W) : KahlerTopAlt n W :=
  ((2:ℂ)^n)⁻¹ • (kahlerPairedTensor (fun _ : Fin n => altTwoPair B)).alternatization

theorem kahlerPairedWedgePower_smul (c : ℂ) (B : ActualAltTwo W) :
    kahlerPairedWedgePower n (c • B) = c^n • kahlerPairedWedgePower n B := by
  have h : kahlerPairedTensor (fun _ : Fin n => altTwoPair (c • B)) =
      c^n • kahlerPairedTensor (fun _ : Fin n => altTwoPair B) := by
    apply MultilinearMap.ext
    intro v
    simp only [kahlerPairedTensor_apply,altTwoPair_apply,altTwo_eval_form_smul,
      MultilinearMap.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [kahlerPairedWedgePower,h,cx_alternatization_commutes_smul,kahlerPairedWedgePower,
    smul_smul,smul_smul,mul_comm ((2:ℂ)^n)⁻¹]

def kahlerInterleavedCovectors (p q : Fin n → W →ₗ[ℂ] ℂ) : Slots → W →ₗ[ℂ] ℂ :=
  fun s => if s.2 then q s.1 else p s.1

def kahlerLocalBoolFlip (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else 1

def kahlerPackedFlip (b : Fin n → Bool) : Equiv.Perm Slots :=
  Equiv.prodCongrRight (fun j => kahlerLocalBoolFlip (b j))

def kahlerFlipWeight (b : Bool) : ℂ := if b then -1 else 1

theorem kahlerPackedFlip_pair (b : Fin n → Bool) (j : Fin n) :
    kahlerPackedFlip b (j,false) = (j,b j) ∧
    kahlerPackedFlip b (j,true) = (j,!(b j)) := by
  change (j,kahlerLocalBoolFlip (b j) false) = (j,b j) ∧
    (j,kahlerLocalBoolFlip (b j) true) = (j,!(b j))
  cases (b j) <;> exact ⟨rfl,rfl⟩

theorem kahlerFlipWeightTotal (b : Fin n → Bool) :
    ∏ j, kahlerFlipWeight (b j) = ((Equiv.Perm.sign (kahlerPackedFlip b) : ℤ) : ℂ) := by
  have h (c : Bool) : kahlerFlipWeight c = ((Equiv.Perm.sign (kahlerLocalBoolFlip c) : ℤ) : ℂ) := by
    cases c
    · simp [kahlerFlipWeight,kahlerLocalBoolFlip]
    · rw [show kahlerLocalBoolFlip true = Equiv.swap false true from rfl,
        Equiv.Perm.sign_swap (by decide : false ≠ true)]
      simp [kahlerFlipWeight]
  rw [kahlerPackedFlip,Equiv.Perm.sign_prodCongrRight,Units.coe_prod,Int.cast_prod]
  simp only [h]

theorem kahlerCovectorProduct_domCongr (f : Slots → W →ₗ[ℂ] ℂ) (σ : Equiv.Perm Slots) :
    (cxCovectorProduct f).domDomCongr σ = cxCovectorProduct (f ∘ σ.symm) := by
  apply MultilinearMap.ext
  intro x
  simp only [MultilinearMap.domDomCongr_apply,cx_covector_product_apply,Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ (fun i => by rw [σ.symm_apply_apply])

theorem kahler_det_wedge_reindex (f : Slots → W →ₗ[ℂ] ℂ) (σ : Equiv.Perm Slots) :
    (cxDetWedge f).domDomCongr σ = cxDetWedge (f ∘ σ.symm) := by
  apply AlternatingMap.ext
  intro x
  change cxDetWedge f (x ∘ σ) = cxDetWedge (f ∘ σ.symm) x
  rw [cx_det_wedge_apply,cx_det_wedge_apply]
  let B := cxCovectorMatrix (f ∘ σ.symm) x
  have h : cxCovectorMatrix f (x ∘ σ) = B.submatrix σ σ := by
    ext i j
    simp [B,cxCovectorMatrix]
  rw [h,Matrix.det_submatrix_equiv_self]

theorem kahler_alternatized_product_flip (f : Slots → W →ₗ[ℂ] ℂ) (σ : Equiv.Perm Slots) :
    ((cxCovectorProduct f).domDomCongr σ).alternatization =
      Equiv.Perm.sign σ • cxDetWedge f := by
  rw [kahlerCovectorProduct_domCongr,cx_alternatization_product_is_det,
    ← kahler_det_wedge_reindex,AlternatingMap.domDomCongr_perm]

theorem kahlerPaired_decomposable_expansion (p q : Fin n → W →ₗ[ℂ] ℂ) :
    kahlerPairedTensor (fun j => altTwoPair (altTwoCovectorWedge (p j) (q j))) =
      ∑ b : Fin n → Bool, (∏ j, kahlerFlipWeight (b j)) •
        (cxCovectorProduct (kahlerInterleavedCovectors p q)).domDomCongr (kahlerPackedFlip b) := by
  apply MultilinearMap.ext
  intro v
  let f (j : Fin n) (c : Bool) :=
    kahlerFlipWeight c * (p j (v (j,c)) * q j (v (j,!c)))
  have hsum (j : Fin n) :
      (p j (v (j,false)) * q j (v (j,true)) - p j (v (j,true)) * q j (v (j,false))) =
        ∑ c : Bool, f j c := by
    rw [Fintype.sum_bool]
    change (p j (v (j,false)) * q j (v (j,true)) - p j (v (j,true)) * q j (v (j,false))) =
      (-1 : ℂ) * (p j (v (j,true)) * q j (v (j,false))) +
      (1 : ℂ) * (p j (v (j,false)) * q j (v (j,true)))
    ring
  simp only [kahlerPairedTensor_apply,altTwoPair_apply,altTwo_covector_wedge_eval,hsum,
    Fintype.prod_sum,MultilinearMap.sum_apply,MultilinearMap.smul_apply,smul_eq_mul,
    MultilinearMap.domDomCongr_apply,cx_covector_product_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_bool,(kahlerPackedFlip_pair b j).1,(kahlerPackedFlip_pair b j).2]
  simp [f,kahlerInterleavedCovectors,mul_comm]

theorem kahlerAlternatize_decomposable_pairs (p q : Fin n → W →ₗ[ℂ] ℂ) :
    (kahlerPairedTensor (fun j => altTwoPair (altTwoCovectorWedge (p j) (q j)))).alternatization =
      (2:ℂ)^n • cxDetWedge (kahlerInterleavedCovectors p q) := by
  rw [kahlerPaired_decomposable_expansion,map_sum]
  let A := cxDetWedge (kahlerInterleavedCovectors p q)
  have he (b : Fin n → Bool) :
      ((∏ j, kahlerFlipWeight (b j)) •
        (cxCovectorProduct (kahlerInterleavedCovectors p q)).domDomCongr (kahlerPackedFlip b)).alternatization =
      A := by
    rw [cx_alternatization_commutes_smul,kahler_alternatized_product_flip,kahlerFlipWeightTotal]
    change ((Equiv.Perm.sign (kahlerPackedFlip b) : ℤ) : ℂ) •
      (Equiv.Perm.sign (kahlerPackedFlip b) • A) = A
    rcases Int.units_eq_one_or (Equiv.Perm.sign (kahlerPackedFlip b)) with h|h <;>
      simp [h,Units.smul_def]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_smul_eq_nsmul ℂ (2^n : ℕ) A).symm

#print axioms kahlerPairedProduct_update
#print axioms kahlerPairedTensor_apply
#print axioms kahlerPairedWedgePower_smul
#print axioms kahlerPackedFlip_pair
#print axioms kahlerFlipWeightTotal
#print axioms kahlerCovectorProduct_domCongr
#print axioms kahler_det_wedge_reindex
#print axioms kahler_alternatized_product_flip
#print axioms kahlerPaired_decomposable_expansion
#print axioms kahlerAlternatize_decomposable_pairs

end CannasHarness.Ch16KahlerTop
