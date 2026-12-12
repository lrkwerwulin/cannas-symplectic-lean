import Mathlib.Topology.Path

/-! Native path cuts and simple concatenations, including a closed
join which may identify its initial and terminal parameters only. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05SimplePathCutAndJoin
open Set Function Topology unitInterval

variable {X : Type*} [TopologicalSpace X] {x y z : X}

def cutPath (α : Path x y) (u v : I) : Path (α u) (α v) where
  toFun := α ∘ Set.Icc.convexComb u v
  continuous_toFun := α.continuous.comp (Set.Icc.continuous_convexComb _ _)
  source' := by simp
  target' := by simp

theorem cutPath_injective (α : Path x y) (hα : Injective α) {u v : I} (huv : u < v) :
    Injective (cutPath α u v) := by
  intro s t h
  have hst := congrArg (fun q : I => (q : ℝ)) (hα h)
  change (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) =
    (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) at hst
  have huv' : (u : ℝ) < v := huv
  apply Subtype.ext
  have ht : (s : ℝ) * ((v : ℝ) - (u : ℝ)) = (t : ℝ) * ((v : ℝ) - (u : ℝ)) := by linarith
  exact mul_right_cancel₀ (ne_of_gt (sub_pos.mpr huv')) ht

theorem cutPath_range_subset (α : Path x y) {u v : I} (huv : u ≤ v) :
    range (cutPath α u v) ⊆ α '' Icc u v := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Set.Icc.convexComb u v t, ⟨?_, ?_⟩, rfl⟩
  · change (u : ℝ) ≤ (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ)
    have hh := mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ v from huv) t.2.1
    linarith
  · change (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤ (v : ℝ)
    have hh := mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ v from huv) (sub_nonneg.mpr t.2.2)
    linarith

theorem cutPath_range_subset_range (α : Path x y) (u v : I) :
    range (cutPath α u v) ⊆ range α := by
  rintro _ ⟨t, rfl⟩
  exact ⟨Set.Icc.convexComb u v t, rfl⟩

private def leftHalf (t : I) (h : (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩

private def rightHalf (t : I) (h : ¬ (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

private theorem trans_left (P : Path x y) (Q : Path y z) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    P.trans Q t = P (leftHalf t ht) := by
  rw [Path.trans_apply, dif_pos ht]
  rfl

private theorem trans_right (P : Path x y) (Q : Path y z) (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    P.trans Q t = Q (rightHalf t ht) := by
  rw [Path.trans_apply, dif_neg ht]
  rfl

private theorem leftHalf_inj {s t : I} {hs : (s : ℝ) ≤ 1 / 2} {ht : (t : ℝ) ≤ 1 / 2}
    (h : leftHalf s hs = leftHalf t ht) : s = t := by
  have he := congrArg (fun u : I => (u : ℝ)) h
  change 2 * (s : ℝ) = 2 * (t : ℝ) at he
  exact Subtype.ext (by linarith)

private theorem rightHalf_inj {s t : I} {hs : ¬ (s : ℝ) ≤ 1 / 2} {ht : ¬ (t : ℝ) ≤ 1 / 2}
    (h : rightHalf s hs = rightHalf t ht) : s = t := by
  have he := congrArg (fun u : I => (u : ℝ)) h
  change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at he
  exact Subtype.ext (by linarith)

private theorem rightHalf_ne_zero {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    rightHalf t ht ≠ 0 := by
  intro h
  have he := congrArg (fun u : I => (u : ℝ)) h
  change 2 * (t : ℝ) - 1 = 0 at he
  exact ht (by linarith)

private theorem rightHalf_ne_one {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (hle : t < 1) :
    rightHalf t ht ≠ 1 := by
  intro h
  have he := congrArg (fun u : I => (u : ℝ)) h
  change 2 * (t : ℝ) - 1 = 1 at he
  have hle' : (t : ℝ) < 1 := hle
  linarith

private theorem trans_injOn_of_cross_impossible (P : Path x y) (Q : Path y z)
    (hP : Injective P) (hQ : Injective Q) (T : Set I)
    (hcross : ∀ s ∈ T, ∀ t ∈ T, ∀ (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2),
      P (leftHalf s hs) ≠ Q (rightHalf t ht)) :
    InjOn (P.trans Q) T := by
  intro s hsS t htS h
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [trans_left P Q s hs] at h
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [trans_left P Q t ht] at h
      exact leftHalf_inj (hP h)
    · rw [trans_right P Q t ht] at h
      exact False.elim (hcross s hsS t htS hs ht h)
  · rw [trans_right P Q s hs] at h
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [trans_left P Q t ht] at h
      exact False.elim (hcross t htS s hsS ht hs h.symm)
    · rw [trans_right P Q t ht] at h
      exact rightHalf_inj (hQ h)

theorem trans_simple_arc (P : Path x y) (Q : Path y z)
    (hP : Injective P) (hQ : Injective Q) (hjoin : range P ∩ range Q ⊆ {y}) :
    Injective (P.trans Q) := by
  have h := trans_injOn_of_cross_impossible P Q hP hQ univ (by
    intro s _ t _ hs ht he
    have hy : P (leftHalf s hs) = y := hjoin ⟨mem_range_self _, ⟨_, he.symm⟩⟩
    exact rightHalf_ne_zero ht (hQ (he.symm.trans (hy.trans Q.source.symm))))
  exact fun _ _ he => h (mem_univ _) (mem_univ _) he

theorem trans_simple_loop (P : Path x y) (Q : Path y x)
    (hP : Injective P) (hQ : Injective Q) (hjoin : range P ∩ range Q ⊆ {x, y}) :
    InjOn (P.trans Q) (Iio (1 : I)) := by
  apply trans_injOn_of_cross_impossible P Q hP hQ
  intro s _ t htI hs ht he
  have hy : P (leftHalf s hs) ∈ ({x, y} : Set X) := hjoin ⟨mem_range_self _, ⟨_, he.symm⟩⟩
  rcases hy with hy | hy
  · exact rightHalf_ne_one ht htI (hQ (he.symm.trans (hy.trans Q.target.symm)))
  · exact rightHalf_ne_zero ht (hQ (he.symm.trans (hy.trans Q.source.symm)))

#print axioms cutPath_injective
#print axioms cutPath_range_subset
#print axioms trans_simple_arc
#print axioms trans_simple_loop
end CannasHarness.Ch05SimplePathCutAndJoin
