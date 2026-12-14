import CannasHarness.Chapter16ActualHW12ProjectivePivotOverlap

/-! Relabeling homogeneous coordinates gives an explicit conjugacy
between genuine ordinary projective pivot charts. Both the actual
overlap source and the literal coordinate function are compared. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section

open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "K" => Fin (n+1)
local notation "V" => HW12ChartCoord n
local notation "i₁" => (Fin.succ (0 : K))

def hw12ProjectivePairPerm (i j : H) : Equiv.Perm H :=
  let a := Equiv.swap 0 i
  (Equiv.swap i₁ (a.symm j)).trans a

theorem hw12ProjectivePairPerm_zero (i j : H) (h : i ≠ j) :
    hw12ProjectivePairPerm i j 0 = i := by
  let a := Equiv.swap (0 : H) i
  have ha0 : a 0 = i := Equiv.swap_apply_left _ _
  have hk : (0 : H) ≠ a.symm j := by
    intro e
    have hh := congrArg a e
    rw [ha0,Equiv.apply_symm_apply] at hh
    exact h hh
  change a (Equiv.swap i₁ (a.symm j) 0) = i
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _)) hk,ha0]

theorem hw12ProjectivePairPerm_one (i j : H) :
    hw12ProjectivePairPerm i j i₁ = j := by
  let a := Equiv.swap (0 : H) i
  change a (Equiv.swap i₁ (a.symm j) i₁) = j
  rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]

def hw12ProjectivePivotIndexPerm (e : Equiv.Perm H) (i : H) : Equiv.Perm K :=
  (ordinarySkipPivot i).trans ((e.subtypeEquiv
    (fun k => show k ≠ i ↔ e k ≠ e i from e.injective.ne_iff.symm)).trans
    (ordinarySkipPivot (e i)).symm)

theorem hw12ProjectivePivotIndexPerm_lifts (e : Equiv.Perm H) (i : H) (l : K) :
    (e i).succAbove (hw12ProjectivePivotIndexPerm e i l) = e (i.succAbove l) := by
  let e' : {k : H // k ≠ i} ≃ {k : H // k ≠ e i} :=
    e.subtypeEquiv (fun k => show k ≠ i ↔ e k ≠ e i from e.injective.ne_iff.symm)
  exact congrArg Subtype.val
    ((ordinarySkipPivot (e i)).apply_symm_apply (e' (ordinarySkipPivot i l)))

def hw12CoordPermutationCLM (s : Equiv.Perm K) : V →L[ℂ] V where
  toFun z a := z (s a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi (fun a => continuous_apply (s a))

def hw12ProjectivePivotRelabel (e : Equiv.Perm H) (i : H) : V →L[ℂ] V :=
  hw12CoordPermutationCLM (hw12ProjectivePivotIndexPerm e i)

def hw12AllPivotSlice (i : H) (z : V) : NonzeroVector (n+1+1) :=
  sliceVector i ((ordinaryModelEquiv i).symm z)

theorem hw12AllPivotSlice_pivot (i : H) (z : V) :
    (hw12AllPivotSlice i z).val i = 1 := sliceVector_pivot _ _

theorem hw12AllPivotSlice_skip (i : H) (z : V) (k : K) :
    (hw12AllPivotSlice i z).val (i.succAbove k) = z k := by
  have h : ordinarySkipPivot i k = ⟨i.succAbove k,Fin.succAbove_ne _ _⟩ := rfl
  rw [hw12AllPivotSlice,sliceVector_transverse i _ _ (Fin.succAbove_ne _ _)]
  change z ((ordinarySkipPivot i).symm ⟨i.succAbove k,Fin.succAbove_ne _ _⟩) = z k
  rw [← h,Equiv.symm_apply_apply]

theorem hw12AllPivotSlice_relabel (e : Equiv.Perm H) (i j : H) (z : V) :
    (hw12AllPivotSlice i (hw12ProjectivePivotRelabel e i z)).val j =
      (hw12AllPivotSlice (e i) z).val (e j) := by
  by_cases hj : j = i
  · subst j
    rw [hw12AllPivotSlice_pivot,hw12AllPivotSlice_pivot]
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hj
    rw [← hl,hw12AllPivotSlice_skip]
    change z (hw12ProjectivePivotIndexPerm e i l) = _
    rw [← hw12ProjectivePivotIndexPerm_lifts e i l,hw12AllPivotSlice_skip]

def hw12ActualProjectiveTransition (i j : H) : OpenPartialHomeomorph V V :=
  (ordinaryStdChart i).symm.trans (ordinaryStdChart j)

theorem hw12ActualProjectiveTransition_source (i j : H) (z : V) :
    z ∈ (hw12ActualProjectiveTransition i j).source ↔ (hw12AllPivotSlice i z).val j ≠ 0 := by
  rw [hw12ActualProjectiveTransition,ordinaryStdTransition_source]
  rfl

theorem hw12ActualProjectiveTransition_ratio (i j : H) (z : V)
    (hz : z ∈ (hw12ActualProjectiveTransition i j).source) (k : K) :
    hw12ActualProjectiveTransition i j z k =
      (hw12AllPivotSlice i z).val (j.succAbove k) / (hw12AllPivotSlice i z).val j := by
  have hj := (hw12ActualProjectiveTransition_source i j z).mp hz
  change ordinaryStdChart j
    (complexQuotientMk (ordinaryWeights (n+1+1)) (hw12AllPivotSlice i z)) k = _
  exact ordinaryStdChart_mk j _ hj k

theorem hw12ActualProjectiveTransition_source_relabel (e : Equiv.Perm H) (i j : H) (z : V) :
    hw12ProjectivePivotRelabel e i z ∈ (hw12ActualProjectiveTransition i j).source ↔
      z ∈ (hw12ActualProjectiveTransition (e i) (e j)).source := by
  rw [hw12ActualProjectiveTransition_source,hw12ActualProjectiveTransition_source,
    hw12AllPivotSlice_relabel]

theorem hw12ActualProjectiveTransition_relabel_eqOn (e : Equiv.Perm H) (i j : H) :
    EqOn (hw12ProjectivePivotRelabel e j ∘
      (hw12ActualProjectiveTransition (e i) (e j) : V → V))
      ((hw12ActualProjectiveTransition i j : V → V) ∘ hw12ProjectivePivotRelabel e i)
      (hw12ActualProjectiveTransition (e i) (e j)).source := by
  intro z hz
  have hz' := (hw12ActualProjectiveTransition_source_relabel e i j z).mpr hz
  funext l
  change hw12ActualProjectiveTransition (e i) (e j) z (hw12ProjectivePivotIndexPerm e j l) =
    hw12ActualProjectiveTransition i j (hw12ProjectivePivotRelabel e i z) l
  rw [hw12ActualProjectiveTransition_ratio _ _ _ hz,hw12ActualProjectiveTransition_ratio _ _ _ hz',
    hw12AllPivotSlice_relabel,hw12AllPivotSlice_relabel,hw12ProjectivePivotIndexPerm_lifts]

#print axioms hw12ProjectivePairPerm_zero
#print axioms hw12ProjectivePairPerm_one
#print axioms hw12ProjectivePivotIndexPerm_lifts
#print axioms hw12AllPivotSlice_skip
#print axioms hw12AllPivotSlice_relabel
#print axioms hw12ActualProjectiveTransition_source
#print axioms hw12ActualProjectiveTransition_ratio
#print axioms hw12ActualProjectiveTransition_source_relabel
#print axioms hw12ActualProjectiveTransition_relabel_eqOn

end CannasHarness.Ch16HW12Log
