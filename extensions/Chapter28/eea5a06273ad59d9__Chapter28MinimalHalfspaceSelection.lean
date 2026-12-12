import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-! Actual irredundant selection from a given finite H-presentation.
The original normals and bounds are retained; a genuine point violating
ONLY each selected constraint is constructed by minimal cardinality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set
namespace CannasHarness.Chapter28MinimalHalfspaceSelection
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

def selectedHalfspaceCarrier (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (s : Finset I) : Set V :=
  {x | ∀i∈s,L i x≤c i}

structure ActualIrredundantHalfspaceSelection (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V) where
  indices : Finset I
  carrier : P=selectedHalfspaceCarrier L c indices
  independent_violation : ∀i∈indices,∃y : V,
    (∀j∈indices,j≠i→L j y≤c j) ∧ c i<L i y

/-- No irredundancy or separate constraint witnesses are supplied. -/
theorem exists_actual_irredundant_halfspace_selection (L : I→V→L[ℝ]ℝ) (c : I→ℝ)
    (P : Set V) (hP : P={x : V | ∀i,L i x≤c i}) :
    Nonempty (ActualIrredundantHalfspaceSelection L c P) := by
  classical
  have hex : ∃n : ℕ,∃s : Finset I,s.card=n ∧ P=selectedHalfspaceCarrier L c s := by
    refine ⟨Finset.univ.card,Finset.univ,rfl,?_⟩
    simpa only [selectedHalfspaceCarrier,Finset.mem_univ,forall_const] using hP
  obtain ⟨s,hs,hEq⟩ := Nat.find_spec hex
  refine ⟨⟨s,hEq,?_⟩⟩
  intro i hi
  have hErase : P≠selectedHalfspaceCarrier L c (s.erase i) := by
    intro he
    have hmin : Nat.find hex≤(s.erase i).card := Nat.find_min' hex ⟨s.erase i,rfl,he⟩
    have hlt := Finset.card_erase_lt_of_mem hi
    rw [hs] at hlt
    exact (not_le_of_gt hlt) hmin
  have hnot : ¬selectedHalfspaceCarrier L c (s.erase i)⊆P := by
    intro hsub
    apply hErase
    refine Set.Subset.antisymm ?_ hsub
    intro x hx
    rw [hEq] at hx
    intro j hj
    exact hx j (Finset.mem_of_mem_erase hj)
  obtain ⟨y,hy,hyNot⟩ := Set.not_subset.mp hnot
  have hviolate : c i<L i y := by
    by_contra hh
    apply hyNot
    rw [hEq]
    intro j hj
    by_cases hji : j=i
    · subst j
      exact not_lt.mp hh
    · exact hy j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  exact ⟨y,fun j hj hji ↦ hy j (Finset.mem_erase.mpr ⟨hji,hj⟩),hviolate⟩

def actualIrredundantHalfspaceSelection (L : I→V→L[ℝ]ℝ) (c : I→ℝ)
    (P : Set V) (hP : P={x : V | ∀i,L i x≤c i}) :
    ActualIrredundantHalfspaceSelection L c P :=
  Classical.choice (exists_actual_irredundant_halfspace_selection L c P hP)

end CannasHarness.Chapter28MinimalHalfspaceSelection
