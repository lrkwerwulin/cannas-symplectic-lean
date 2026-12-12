import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A true finite ORDERED interval subdivision subordinate to an actual
open cover. Closed consecutive cells, their shared endpoints and their
union are all retained, so a later gluing induction cannot substitute an
unordered subcover for a compatible one-dimensional chain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter Topology Metric
namespace CannasHarness.Chapter28OrderedIntervalComparisonCover

/-- An increasing finite mesh covers the whole actual interval by its
adjacent closed cells. The proof uses a genuine least mesh index. -/
theorem increasing_mesh_closed_cells_cover (c : ℕ → ℝ) (hc : StrictMono c)
    (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ∈ Icc (c 0) (c N)) :
    ∃ i : Fin N, t ∈ Icc (c i.val) (c (i.val+1)) := by
  by_cases he : t = c 0
  · refine ⟨⟨0,hN⟩,?_⟩
    rw [he]
    exact ⟨le_rfl,(hc (show (0 : ℕ) < 1 by omega)).le⟩
  · have hlt : c 0 < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    have hex : ∃ k : ℕ, t ≤ c k := ⟨N,ht.2⟩
    let k := Nat.find hex
    have hk : t ≤ c k := Nat.find_spec hex
    have hkN : k ≤ N := Nat.find_min' hex ht.2
    have hkPos : 0 < k := by
      by_contra! hn
      have he0 : k = 0 := by omega
      rw [he0] at hk
      linarith
    have hPrev : c (k-1) < t := lt_of_not_ge (Nat.find_min hex (by omega))
    refine ⟨⟨k-1,by omega⟩,hPrev.le,?_⟩
    simpa only [Nat.sub_add_cancel hkPos] using hk

/-- CONSTRUCT a finite ordered mesh and one original cover member for
each consecutive closed cell. No finite/ordered refinement, chain or
Lebesgue number is supplied. Every interval point belongs to a cell. -/
theorem exists_ordered_interval_cover {ι : Type*} (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (a b : ℝ) (hab : a < b)
    (hCover : Icc a b ⊆ ⋃ i, U i) :
    ∃ (N : ℕ), 0 < N ∧ ∃ (c : ℕ → ℝ) (index : Fin N → ι),
      StrictMono c ∧ c 0 = a ∧ c N = b ∧
      (∀ i : Fin N, Icc (c i.val) (c (i.val+1)) ⊆ U (index i)) ∧
      ∀ t ∈ Icc a b, ∃ i : Fin N, t ∈ Icc (c i.val) (c (i.val+1)) := by
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU hCover
  obtain ⟨N,hBig⟩ := exists_nat_gt ((b-a)/δ)
  have hNp : (0 : ℝ) < N := lt_trans (div_pos (sub_pos.mpr hab) hδ) hBig
  have hN : 0 < N := by exact_mod_cast hNp
  let step : ℝ := (b-a)/N
  have hStep : 0 < step := div_pos (sub_pos.mpr hab) hNp
  have hStepδ : step < δ := by
    change (b-a)/(N : ℝ) < δ
    apply (div_lt_iff₀ hNp).mpr
    have hh := (div_lt_iff₀ hδ).mp hBig
    nlinarith
  let c : ℕ → ℝ := fun i ↦ a+step*i
  have hMono : StrictMono c := by
    intro i j hij
    change a+step*(i : ℝ) < a+step*(j : ℝ)
    have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith [mul_lt_mul_of_pos_left hijR hStep]
  have h0 : c 0 = a := by simp [c]
  have hLast : c N = b := by
    dsimp [c,step]
    rw [div_mul_cancel₀ _ hNp.ne']
    ring
  have hMesh (i : Fin N) : c i.val ∈ Icc a b := by
    rw [← h0,← hLast]
    exact ⟨hMono.monotone (Nat.zero_le _),hMono.monotone i.isLt.le⟩
  choose index hIndex using (fun i : Fin N ↦ hLeb (c i.val) (hMesh i))
  refine ⟨N,hN,c,index,hMono,h0,hLast,?_,?_⟩
  · intro i t ht
    apply hIndex i
    change dist t (c i.val) < δ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hDiff : c (i.val+1)-c i.val = step := by
      simp only [c,Nat.cast_add,Nat.cast_one]
      ring
    have hle : t-c i.val ≤ step := by linarith [ht.2]
    exact hle.trans_lt hStepδ
  · intro t ht
    apply increasing_mesh_closed_cells_cover c hMono N hN t
    rwa [h0,hLast]

end CannasHarness.Chapter28OrderedIntervalComparisonCover
