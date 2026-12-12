import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! The exact permutations of paired Darboux slots which can survive
the Pfaffian sum. They are parametrized by a permutation of pairs
and an independent flip in each pair, with full sign calibration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
open Set Function Equiv
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

def pairSlotFlip (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else 1

@[simp] theorem pair_slot_flip_false (b : Bool) : pairSlotFlip b false=b := by
  cases b <;> decide

@[simp] theorem pair_slot_flip_true (b : Bool) : pairSlotFlip b true=(!b) := by
  cases b <;> decide

variable {J : Type*}
local notation "Slots" => (J×Bool)

def PairedPermutation (σ : Equiv.Perm Slots) : Prop :=
  ∀ i : J, (σ (i,true)).1=(σ (i,false)).1

def pairPermutation (π : Equiv.Perm J) (b : J→Bool) : Equiv.Perm Slots :=
  Equiv.prodCongr π (Equiv.refl Bool) * Equiv.prodCongrRight (fun i => pairSlotFlip (b i))

@[simp] theorem pair_permutation_apply (π : Equiv.Perm J) (b : J→Bool) (i : J) (c : Bool) :
    pairPermutation π b (i,c)=(π i,pairSlotFlip (b i) c) := rfl

theorem pair_permutation_is_paired (π : Equiv.Perm J) (b : J→Bool) :
    PairedPermutation (pairPermutation π b) := fun _ => rfl

variable [Fintype J] [DecidableEq J]

instance pairedPermutationDecidable (σ : Equiv.Perm Slots) : Decidable (PairedPermutation σ) := by
  unfold PairedPermutation
  infer_instance

omit [Fintype J] [DecidableEq J] in
private theorem paired_true_slot (σ : Equiv.Perm Slots) (hσ : PairedPermutation σ) (i : J) :
    (σ (i,true)).2=(!(σ (i,false)).2) := by
  have hNe : (σ (i,true)).2 ≠ (σ (i,false)).2 := by
    intro h
    have h0 := congrArg Prod.snd (σ.injective (Prod.ext (hσ i) h))
    cases h0
  have hBool (a b : Bool) (h : a≠b) : a=(!b) := by cases a <;> cases b <;> simp_all
  exact hBool _ _ hNe

/-- No uncounted permutations remain; the decomposition uses the
actual images of the slots, not an arbitrary cardinality witness. -/
def pairPermutationEquiv :
    (Equiv.Perm J × (J→Bool)) ≃ {σ : Equiv.Perm Slots // PairedPermutation σ} := by
  let enc : (Equiv.Perm J × (J→Bool)) → {σ : Equiv.Perm Slots // PairedPermutation σ} :=
    fun q => ⟨pairPermutation q.1 q.2,pair_permutation_is_paired q.1 q.2⟩
  refine Equiv.ofBijective enc ⟨?_,?_⟩
  · rintro ⟨p,b⟩ ⟨q,c⟩ h
    have hPt (i : J) : (p i,b i)=(q i,c i) := by
      have hh := congrArg (fun z : {σ : Equiv.Perm Slots // PairedPermutation σ} => z.1 (i,false)) h
      simpa only [enc,pair_permutation_apply,pair_slot_flip_false] using hh
    exact Prod.ext (Equiv.ext (fun i => congrArg Prod.fst (hPt i)))
      (funext (fun i => congrArg Prod.snd (hPt i)))
  · rintro ⟨σ,hσ⟩
    let g : J→J := fun i => (σ (i,false)).1
    let b : J→Bool := fun i => (σ (i,false)).2
    have hPt (i : J) (c : Bool) : σ (i,c)=(g i,pairSlotFlip (b i) c) := by
      cases c
      · simp only [pair_slot_flip_false,g,b]
      · exact Prod.ext (hσ i) ((paired_true_slot σ hσ i).trans (pair_slot_flip_true (b i)).symm)
    have h0 (i : J) : σ (i,b i)=(g i,false) := by
      rw [hPt]
      have hB : ∀ a : Bool, pairSlotFlip a a=false := by decide
      rw [hB]
    have hI : Injective g := by
      intro i j hij
      have h := (h0 i).trans ((congrArg (fun a : J => (a,false)) hij).trans (h0 j).symm)
      exact congrArg Prod.fst (σ.injective h)
    let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hI)
    refine ⟨(p,b),Subtype.ext (Equiv.ext fun a => ?_)⟩
    obtain ⟨i,c⟩ := a
    exact (hPt i c).symm

theorem pair_permutation_card_exact :
    Fintype.card {σ : Equiv.Perm Slots // PairedPermutation σ} =
      Nat.factorial (Fintype.card J) * 2^(Fintype.card J) := by
  classical
  rw [←Fintype.card_congr (pairPermutationEquiv (J:=J)),Fintype.card_prod,Fintype.card_perm,
    Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ]

/-- Permuting whole pairs is even, while each flipped pair
contributes its actual sign. -/
theorem pair_permutation_sign_exact (π : Equiv.Perm J) (b : J→Bool) :
    Equiv.Perm.sign (pairPermutation π b) = ∏ i : J, Equiv.Perm.sign (pairSlotFlip (b i)) := by
  have hL : Equiv.prodCongr π (Equiv.refl Bool) = Equiv.prodCongrLeft (fun _ : Bool => π) := rfl
  rw [pairPermutation,Equiv.Perm.sign_mul,hL,Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight]
  have hU : (∏ _ : Bool, Equiv.Perm.sign π) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;>
      simp [h,Finset.prod_const]
  rw [hU,one_mul]

#print axioms pair_slot_flip_false
#print axioms pair_slot_flip_true
#print axioms pair_permutation_is_paired
#print axioms pairPermutationEquiv
#print axioms pair_permutation_card_exact
#print axioms pair_permutation_sign_exact
end CannasHarness.Smooth.Ch30ActualTopWedge
