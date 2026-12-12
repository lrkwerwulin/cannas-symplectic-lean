import CannasHarness.Chapter27ActualClosedLayerStackGivesConnectedFibers
import CannasHarness.Chapter27ActualClosedLayerRestrictions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
universe u
variable {M : Type u} [TopologicalSpace M]

/-- Consecutive intervals of any finite increasing HEIGHT list cover
its endpoint interval. No need to identify the correct index by a
floor/rounding oracle. -/
theorem actual_consecutive_height_intervals_cover (c : ℕ → ℝ)
    (n : ℕ) (hn : 0<n) {t : ℝ} (ht : t∈Icc (c 0) (c n)) :
    ∃ k : Fin n, t∈Icc (c k.val) (c (k.val+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      exact ⟨⟨0,Nat.zero_lt_succ _⟩,ht⟩
    · by_cases hcut : t≤c n
      · obtain ⟨k,hk⟩ := ih (Nat.pos_of_ne_zero h0) ⟨ht.1,hcut⟩
        exact ⟨⟨k.val,k.isLt.trans (Nat.lt_succ_self _)⟩,hk⟩
      · exact ⟨⟨n,Nat.lt_succ_self _⟩,⟨le_of_not_ge hcut,ht.2⟩⟩

/-- Genuine Lebesgue-number assembly from centered actual closed
layers. The true compact scalar range has a finite uniform mesh with
each closed cell lying in one original layer, and the actual compact
restriction theorem supplies real connected pieces for that mesh cell.
No assumed mesh, critical values list, or actual connected-fiber premise. -/
theorem actual_compact_centered_layers_force_connected_fibers
    [CompactSpace M] [T2Space M] [ConnectedSpace M] (f : M → ℝ) (hf : Continuous f)
    (hLoc : ∀ t : ℝ, ∃ r>0, Nonempty (ActualClosedBandLayer f (t-r) (t+r))) :
    ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ)) := by
  obtain ⟨x,_hx,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  obtain ⟨y,_hy,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  let a := f x
  let b := f y
  have hRange (z : M) : f z∈Icc a b := ⟨hx (mem_univ z),hy (mem_univ z)⟩
  have hab : a≤b := (hRange x).2
  by_cases he : a=b
  · have hall (z : M) : f z=a := le_antisymm ((hRange z).2.trans he.ge) (hRange z).1
    intro t
    by_cases ht : t=a
    · have hfiber : f ⁻¹' ({t} : Set ℝ)=univ := by
        ext z
        simp only [mem_preimage,mem_singleton_iff,mem_univ,ht,hall]
      rw [hfiber]
      exact isPreconnected_univ
    · have hfiber : f ⁻¹' ({t} : Set ℝ)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact ht ((mem_singleton_iff.mp hz).symm.trans (hall z))
      rw [hfiber]
      exact isPreconnected_empty
  · have hab' : a<b := lt_of_le_of_ne hab he
    choose r hr hLayer using hLoc
    let O (t : ℝ) := Ioo (t-r t) (t+r t)
    have hO : Icc a b ⊆ ⋃ t, O t := by
      intro z _hz
      exact mem_iUnion.mpr ⟨z,⟨by linarith [hr z],by linarith [hr z]⟩⟩
    obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun t : ℝ => (isOpen_Ioo : IsOpen (O t))) hO
    obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
    let n := N+1
    have hn : 0<n := Nat.succ_pos _
    have hnR : 0<(n : ℝ) := by exact_mod_cast hn
    let step := (b-a)/(n : ℝ)
    have hstep : 0<step := div_pos (sub_pos.mpr hab') hnR
    have hNle : (N : ℝ)≤(n : ℝ) := by exact_mod_cast Nat.le_succ N
    have hSmall : step<δ := by
      dsimp [step]
      apply (div_lt_iff₀ hnR).mpr
      calc
        b-a < (N : ℝ)*δ := (div_lt_iff₀ hδ).mp hN
        _ ≤ (n : ℝ)*δ := mul_le_mul_of_nonneg_right hNle hδ.le
        _ = δ*(n : ℝ) := mul_comm _ _
    let c (i : ℕ) := a+(i : ℝ)*step
    have hc0 : c 0=a := by simp [c]
    have hcn : c n=b := by
      dsimp only [c,step]
      field_simp [hnR.ne']; ring
    have hStep (i : ℕ) : c (i+1)=c i+step := by simp only [c,Nat.cast_add,Nat.cast_one]; ring
    have hMon : StrictMono c := by
      intro i j hij
      have hij' : (i : ℝ)<(j : ℝ) := by exact_mod_cast hij
      change a+(i : ℝ)*step < a+(j : ℝ)*step
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hij' hstep)
    have hCells (k : Fin n) : Nonempty (ActualClosedBandLayer f (c k.val) (c (k.val+1))) := by
      have hkI : c k.val ∈ Icc a b := by
        rw [← hc0,← hcn]
        exact ⟨hMon.monotone (Nat.zero_le _),hMon.monotone k.isLt.le⟩
      obtain ⟨z,hz⟩ := hLeb _ hkI
      have hSub : Icc (c k.val) (c (k.val+1)) ⊆ Icc (z-r z) (z+r z) := by
        intro q hq
        have hBall : q∈ball (c k.val) δ := by
          rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hq.1)]
          linarith [hq.2,hStep k.val,hSmall]
        exact Ioo_subset_Icc_self (hz hBall)
      obtain ⟨P⟩ := hLayer z
      exact actual_closed_layer_restrict f hf _ _ _ _ P hSub
    let L (k : Fin n) : ActualClosedBandLayer f (c k.val) (c (k.val+1)) :=
      Classical.choice (hCells k)
    refine actual_ordered_closed_layers_give_connected_fibers f n c (fun i j hij _ => hMon hij) L ?_
    intro z
    apply actual_consecutive_height_intervals_cover c n hn
    rw [hc0,hcn]
    exact hRange z

#print axioms actual_consecutive_height_intervals_cover
#print axioms actual_compact_centered_layers_force_connected_fibers
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
