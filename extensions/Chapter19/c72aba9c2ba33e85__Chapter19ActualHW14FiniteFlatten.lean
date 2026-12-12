import CannasHarness.Chapter19ActualHW14FlatPieces
import Mathlib.Algebra.BigOperators.Fin

/-! Actual finite smoothing of a piecewise smooth path without changing
its length. The interval breakpoints are arbitrary and every piece
uses the same original Riemannian metric. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval BigOperators

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

theorem exists_book_flattened_finite_partition (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {n : ℕ} (t : Fin (n+1) → ℝ) (hm : StrictMono t)
    (hγ : ∀ i : Fin n, ContMDiffOn IR IE ∞ γ (Icc (t i.castSucc) (t i.succ))) :
    ∃ δ : ℝ → M, ContMDiff IR IE ∞ δ ∧ δ (t 0) = γ (t 0) ∧
      δ (t (Fin.last n)) = γ (t (Fin.last n)) ∧
      δ =ᶠ[𝓝 (t 0)] (fun _ => γ (t 0)) ∧
      δ =ᶠ[𝓝 (t (Fin.last n))] (fun _ => γ (t (Fin.last n))) ∧
      bookArcLength G δ (t 0) (t (Fin.last n)) =
        ∑ i : Fin n, bookArcLength G γ (t i.castSucc) (t i.succ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => γ (t 0),contMDiff_const,rfl,?_,EventuallyEq.rfl,?_,?_⟩
    · simp
    · simp
    · simp [bookArcLength]
  | succ n ih =>
    let p : Fin (n+1) → ℝ := fun j => t j.castSucc
    let a := t 0
    let b := p (Fin.last n)
    let c := t (Fin.last (n+1))
    have hidx (j : Fin n) : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    have hpa : p 0 = a := by simp [p,a]
    have hcell (j : Fin n) : ContMDiffOn IR IE ∞ γ (Icc (p j.castSucc) (p j.succ)) := by
      simpa only [p,hidx] using hγ j.castSucc
    obtain ⟨α,hα,ha,hb,hαa,hαb,hLα⟩ := ih p (hm.comp Fin.strictMono_castSucc) hcell
    have hbc : b < c := by
      simpa only [p,b,c,Fin.succ_last] using hm (show (Fin.last n).castSucc < (Fin.last n).succ from Fin.castSucc_lt_succ)
    have hab : a ≤ b := hm.monotone (Fin.zero_le _)
    have hlast : ContMDiffOn IR IE ∞ γ (Icc b c) := by
      simpa only [p,b,c,Fin.succ_last] using hγ (Fin.last n)
    obtain ⟨β,hβ,hβb,hβc,hβg,hβc',hLβ⟩ :=
      exists_book_flattened_smooth_piece G hbc hlast
    have hβg' : β =ᶠ[𝓝 b] (fun _ => α b) := by
      rw [show α b = γ b from hb]
      exact hβg
    let δ := fun x : ℝ => if x ≤ b then α x else β x
    have hδ : ContMDiff IR IE ∞ δ := by
      apply book_splice_two_flat_paths hα hβ ?_ hβg'
      rw [show α b = γ b from hb]
      exact hαb
    have hδa : δ a = γ a := by simpa only [δ,if_pos hab,hpa] using ha
    have hδc : δ c = γ c := by simpa only [δ,if_neg hbc.not_ge] using hβc
    have hαag : α =ᶠ[𝓝 a] (fun _ => γ a) := by simpa only [hpa] using hαa
    have hδag : δ =ᶠ[𝓝 a] (fun _ => γ a) := by
      rcases hab.lt_or_eq with hab'|hab'
      · filter_upwards [hαag,Iio_mem_nhds hab'] with x hx hx'
        change (if x ≤ b then α x else β x) = γ a
        rw [if_pos hx'.le]
        exact hx
      · have hβag : β =ᶠ[𝓝 a] (fun _ => γ a) := by rw [hab']; exact hβg
        filter_upwards [hαag,hβag] with x hx hx'
        change (if x ≤ b then α x else β x) = γ a
        by_cases h : x ≤ b
        · rw [if_pos h]; exact hx
        · rw [if_neg h]; exact hx'
    have hδcg : δ =ᶠ[𝓝 c] (fun _ => γ c) := by
      filter_upwards [hβc',Ioi_mem_nhds hbc] with x hx hx'
      change (if x ≤ b then α x else β x) = γ c
      rw [if_neg hx'.not_ge]
      exact hx
    refine ⟨δ,hδ,hδa,hδc,hδag,hδcg,?_⟩
    have hδL : EqOn δ α (Icc a b) := fun x hx => if_pos hx.2
    have hδR : EqOn δ β (Icc b c) := by
      intro x hx
      rcases hx.1.lt_or_eq with h|h
      · exact if_neg h.not_ge
      · subst x
        change (if b ≤ b then α b else β b) = β b
        rw [if_pos le_rfl,show α b = γ b from hb,hβb]
    change bookArcLength G δ a c = _
    rw [bookArcLength_split_smooth G hab hbc.le (hab.trans_lt hbc) hδ.contMDiffOn,
      bookArcLength_congrOn G hab hδL,bookArcLength_congrOn G hbc.le hδR]
    rw [← hpa]
    change bookArcLength G α (p 0) (p (Fin.last n)) + bookArcLength G β b c = _
    rw [hLα,hLβ,Fin.sum_univ_castSucc]
    simp only [p,b,c,hidx,Fin.succ_last]

#print axioms exists_book_flattened_finite_partition

end CannasHarness.Smooth.Ch19HW14
