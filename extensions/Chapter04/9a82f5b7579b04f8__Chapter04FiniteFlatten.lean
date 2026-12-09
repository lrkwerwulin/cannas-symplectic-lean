import CannasHarness.Chapter04FlatSeam
import Mathlib.Tactic.Linarith

/-! # Collared smooth replacement of a finite piecewise path

Keep every actual partition vertex and every genuine constituent arc
length. At each induction step only the new final piece is flattened;
the already treated prefix is not reparametrized again. The available
verified binary splice is used, not a hypothetical as-if smooth seam. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold Topology
open Set
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04FlatSeam
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04FiniteFlatten

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The genuine data retained by finite seam rounding. The outer collars
allow another smooth piece to be appended without changing the prefix. -/
structure CollaredTrace (g : RiemannianMetric E M) (gamma : ℝ → M)
    {n : ℕ} (knots : Fin (n + 1) → ℝ) where
  curve : ℝ → M
  smooth : ContMDiff IReal IBase ∞ curve
  same_vertex : ∀ i, curve (knots i) = gamma (knots i)
  same_arc : ∀ i : Fin n,
    intervalArcLength g curve (knots i.castSucc) (knots i.succ) =
      intervalArcLength g gamma (knots i.castSucc) (knots i.succ)
  left_collared : ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, s ≤ knots 0 + ρ → curve s = gamma (knots 0)
  right_collared : ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ,
    knots (Fin.last n) - ρ ≤ s → curve s = gamma (knots (Fin.last n))

private theorem splice_smooth (f h : ℝ → M) {c ρ : ℝ}
    (hρ : 0 < ρ) (hf : ContMDiff IReal IBase ∞ f) (hh : ContMDiff IReal IBase ∞ h)
    (hj : f c = h c) (hL : ∀ s, c - ρ < s → s ≤ c → f s = f c)
    (hR : ∀ s, c < s → s < c + ρ → h s = h c) :
    ContMDiff IReal IBase ∞ (splice c f h) := by
  intro x
  let a := min x c - 1
  let b := max x c + 1
  have ha : a ≤ c := by dsimp only [a]; linarith only [min_le_right x c]
  have hb : c ≤ b := by dsimp only [b]; linarith only [le_max_right x c]
  have hxa : a < x := by dsimp only [a]; linarith only [min_le_left x c]
  have hxb : x < b := by dsimp only [b]; linarith only [le_max_left x c]
  have hs : ContMDiffOn IReal IBase ∞ (splice c f h) (Icc a b) :=
    splice_contMDiffOn f h ha hb hρ hf.contMDiffOn hh.contMDiffOn hj hL hR
  exact hs.contMDiffAt (Icc_mem_nhds hxa hxb)

/-- Any strict finite raw partition admits an entirely smooth replacement
which leaves the original time of each vertex and each local length
unchanged. This is the original piecewise carrier, not a smaller class
that excludes genuine corners. -/
theorem exists_collaredTrace (g : RiemannianMetric E M) (gamma : ℝ → M)
    {n : ℕ} (knots : Fin (n + 1) → ℝ) (hmono : StrictMono knots)
    (hp : ∀ i : Fin n, ContMDiffOn IReal IBase ∞ gamma (Icc (knots i.castSucc) (knots i.succ))) :
    Nonempty (CollaredTrace g gamma knots) := by
  revert knots
  induction n with
  | zero =>
      intro knots _ _
      let f : ℝ → M := fun _ ↦ gamma (knots 0)
      have hzero (i : Fin (0 + 1)) : i = 0 := by
        apply Fin.ext
        change i.val = 0
        exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
      have hlast : Fin.last 0 = (0 : Fin 1) := hzero (Fin.last 0)
      refine ⟨⟨f,contMDiff_const,?_,?_,⟨1,one_pos,?_⟩,⟨1,one_pos,?_⟩⟩⟩
      · intro i
        exact congrArg (fun j ↦ gamma (knots j)) (hzero i).symm
      · intro i
        exact Fin.elim0 i
      · intro _ _
        rfl
      · intro _ _
        exact congrArg (fun j ↦ gamma (knots j)) hlast.symm
  | succ n ih =>
      intro knots hmono hp
      let pref : Fin (n + 1) → ℝ := fun i ↦ knots i.castSucc
      have hPref : StrictMono pref :=
        fun _ _ hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hPrefSmooth (i : Fin n) :
          ContMDiffOn IReal IBase ∞ gamma (Icc (pref i.castSucc) (pref i.succ)) := by
        have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        simpa only [pref,hi] using hp i.castSucc
      obtain ⟨p⟩ := ih pref hPref hPrefSmooth
      let a := pref 0
      let c := pref (Fin.last n)
      let b := knots (Fin.last (n + 1))
      have ha0 : a = knots 0 := congrArg knots Fin.castSucc_zero
      have haC : a ≤ c := hPref.monotone (Fin.zero_le _)
      have hcB : c < b := by
        have he : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
        change knots (Fin.last n).castSucc < knots (Fin.last (n + 1))
        rw [← he]
        exact hmono (Fin.last n).castSucc_lt_succ
      have hSeg : ContMDiffOn IReal IBase ∞ gamma (Icc c b) := by
        have he : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
        simpa only [c,b,pref,he] using hp (Fin.last n)
      let f := p.curve
      let h := flatArc gamma c b
      let delta := splice c f h
      have hfC : f c = gamma c := p.same_vertex (Fin.last n)
      have hhC : h c = gamma c := flatArc_left gamma hcB (by linarith)
      have hhB : h b = gamma b := flatArc_right gamma hcB (by linarith)
      have hj : f c = h c := hfC.trans hhC.symm
      obtain ⟨ρL,hρL,hfLeft⟩ := p.left_collared
      obtain ⟨ρP,hρP,hfRight⟩ := p.right_collared
      let ρH := (b - c) / 4
      have hρH : 0 < ρH := by dsimp only [ρH]; linarith
      let ρ := min ρP ρH
      have hρ : 0 < ρ := lt_min hρP hρH
      have hfNear (s : ℝ) (hs : c - ρ < s) (_ : s ≤ c) : f s = f c := by
        have hrad : ρ ≤ ρP := min_le_left _ _
        exact (hfRight s (by linarith)).trans hfC.symm
      have hhNear (s : ℝ) (_ : c < s) (hs : s < c + ρ) : h s = h c := by
        have hrad : ρ ≤ ρH := min_le_right _ _
        have hrad' : s ≤ c + (b - c) / 4 := by change ρ ≤ (b - c) / 4 at hrad; linarith
        exact (flatArc_left gamma hcB hrad').trans hhC.symm
      have hSmooth : ContMDiff IReal IBase ∞ delta :=
        splice_smooth f h hρ p.smooth (flatArc_smooth gamma hcB hSeg) hj hfNear hhNear
      have hLeft : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ a + r → delta s = gamma a := by
        by_cases hac : a < c
        · let r := min ρL ((c - a) / 2)
          have hr : 0 < r := lt_min hρL (by linarith)
          refine ⟨r,hr,?_⟩
          intro s hs
          have hrL : r ≤ ρL := min_le_left _ _
          have hrC : r ≤ (c - a) / 2 := min_le_right _ _
          have hsc : s ≤ c := by linarith
          exact (if_pos hsc).trans (hfLeft s (by linarith))
        · have he : a = c := haC.antisymm (le_of_not_gt hac)
          let r := min ρL ρH
          have hr : 0 < r := lt_min hρL hρH
          refine ⟨r,hr,?_⟩
          intro s hs
          have hrL : r ≤ ρL := min_le_left _ _
          have hrH : r ≤ (b - c) / 4 := min_le_right _ _
          by_cases hsc : s ≤ c
          · exact (if_pos hsc).trans (hfLeft s (by linarith))
          · have hv : h s = gamma c := flatArc_left gamma hcB (by linarith)
            exact (if_neg hsc).trans (hv.trans (congrArg gamma he.symm))
      have hRight : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, b - r ≤ s → delta s = gamma b := by
        refine ⟨ρH,hρH,?_⟩
        intro s hs
        change b - (b - c) / 4 ≤ s at hs
        have hsc : ¬ s ≤ c := by linarith
        exact (if_neg hsc).trans (flatArc_right gamma hcB hs)
      refine ⟨⟨delta,hSmooth,?_,?_,?_,hRight⟩⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact (if_neg hcB.not_ge).trans hhB
        · have hJ : knots j.castSucc ≤ c :=
            hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
          exact (if_pos hJ).trans (p.same_vertex j)
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have he : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
          rw [he]
          exact (intervalArcLength_eqOn g hcB.le (splice_eqOn_right f h c b hj)).trans
            (flatArc_length g gamma hcB (hSeg.mdifferentiableOn (by simp)))
        · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          rw [he]
          have hJ : pref j.succ ≤ c := hPref.monotone (Fin.le_last _)
          have hJ' : pref j.castSucc ≤ pref j.succ := (hPref j.castSucc_lt_succ).le
          have heq : EqOn delta f (Icc (pref j.castSucc) (pref j.succ)) :=
            fun _ hs ↦ if_pos (hs.2.trans hJ)
          exact (intervalArcLength_eqOn g hJ' heq).trans (p.same_arc j)
      · simpa only [ha0] using hLeft

end CannasHarness.Smooth.Ch04FiniteFlatten
