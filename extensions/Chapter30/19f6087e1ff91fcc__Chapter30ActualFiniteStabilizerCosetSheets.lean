import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood
import Mathlib.GroupTheory.Coset.Card

/-! Around a new center, the genuine smaller stabilizer H need
not be normal. Its actual left cosets index disjoint OPEN sheets
of the saturation, not the individual points of an orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section
open Set Function TopologicalSpace Topology
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
open Ch30ActualLiteralSliceIsotropy

variable {K X Q : Type*} [Group K] [MulAction K X] [TopologicalSpace X]
variable {x : X}

def actualStabilizerCosetRep (H : Subgroup K) (r : K ⧸ H) : K := Quotient.out r

theorem actual_stabilizer_coset_rep_class (H : Subgroup K) (r : K ⧸ H) :
    (↑(actualStabilizerCosetRep H r) : K ⧸ H)=r := Quotient.out_eq' r

def actualStabilizerCosetSheet (H : Subgroup K) (S : Set X) (r : K ⧸ H) : Set X :=
  (fun z : X=>actualStabilizerCosetRep H r•z) '' S

theorem actual_stabilizer_coset_sheets_disjoint (U : ActualFiniteIsotropyNeighborhood K x)
    (S : Set X) (hS : S⊆U.carrier) :
    Pairwise (Disjoint on actualStabilizerCosetSheet (MulAction.stabilizer K x) S) := by
  let H := MulAction.stabilizer K x
  intro r s hrs
  let a := actualStabilizerCosetRep H r
  let b := actualStabilizerCosetRep H s
  have hab : b⁻¹*a∉H := by
    intro h
    have he : (b : K ⧸ H)=(a : K ⧸ H) := QuotientGroup.eq.mpr h
    rw [actual_stabilizer_coset_rep_class H s,actual_stabilizer_coset_rep_class H r] at he
    exact hrs he.symm
  apply Set.disjoint_left.mpr
  rintro y ⟨u,hu,huY⟩ ⟨v,hv,hvY⟩
  have huv : (b⁻¹*a)•u=v := by
    change a•u=y at huY
    change b•v=y at hvY
    rw [mul_smul,huY,←hvY,inv_smul_smul]
  exact Set.disjoint_left.mp (U.disjoint_translate _ hab) ⟨u,hS hu,huv⟩ (hS hv)

omit [TopologicalSpace X] in
theorem actual_stabilizer_coset_sheets_saturation (p : X→Q)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v)
    (H : Subgroup K) (C : Set X) (hC : ∀ (a : H) z,z∈C → a.val•z∈C) :
    (⋃ r,actualStabilizerCosetSheet H C r)=p ⁻¹' (p '' C) := by
  ext y
  constructor
  · intro hy
    obtain ⟨r,z,hz,he⟩ := mem_iUnion.mp hy
    exact ⟨z,hz,((hF y z).mpr ⟨actualStabilizerCosetRep H r,he⟩).symm⟩
  · rintro ⟨z,hz,hzy⟩
    obtain ⟨a,ha⟩ := (hF y z).mp hzy.symm
    let r : K ⧸ H := a
    let b := actualStabilizerCosetRep H r
    have h : b⁻¹*a∈H := QuotientGroup.eq.mp (actual_stabilizer_coset_rep_class H r)
    let k : H := ⟨b⁻¹*a,h⟩
    refine mem_iUnion.mpr ⟨r,k.val•z,hC k z hz,?_⟩
    change b•((b⁻¹*a)•z)=y
    rw [←mul_smul,mul_inv_cancel_left]
    exact ha

theorem actual_stabilizer_coset_saturation_open [ContinuousConstSMul K X]
    (U : ActualFiniteIsotropyNeighborhood K x) (p : X→Q)
    (hF : ∀ u v,p u=p v ↔ u∈MulAction.orbit K v) :
    let H := MulAction.stabilizer K x
    (⋃ r : K ⧸ H,actualStabilizerCosetSheet H (U.carrier:Set X) r)=p ⁻¹' (p '' (U.carrier:Set X)) ∧
      Pairwise (Disjoint on actualStabilizerCosetSheet H (U.carrier:Set X)) ∧
      ∀ r,IsOpen (actualStabilizerCosetSheet H (U.carrier:Set X) r) := by
  let H := MulAction.stabilizer K x
  exact ⟨actual_stabilizer_coset_sheets_saturation p hF H U.carrier
    (fun a z hz=>(U.invariant a z).mpr hz),
    actual_stabilizer_coset_sheets_disjoint U U.carrier subset_rfl,
    fun r=>(Homeomorph.smul (actualStabilizerCosetRep H r)).isOpenMap _ U.carrier.isOpen⟩

#print axioms actual_stabilizer_coset_rep_class
#print axioms actual_stabilizer_coset_sheets_disjoint
#print axioms actual_stabilizer_coset_sheets_saturation
#print axioms actual_stabilizer_coset_saturation_open

end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
