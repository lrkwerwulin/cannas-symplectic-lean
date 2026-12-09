import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smooth gluing from the true one-sided Fréchet jets

Closed pieces can be glued across a seam without a prior extension
assumption if their genuine iterated within derivatives agree there.
The proof glues the actual Taylor tower, including every continuity
and differentiability condition, rather than flattening time.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch06ClosedTaylorGlue

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- Agreement off a closed piece gives the corresponding equality of
neighborhood germs, not merely equality on the seam. -/
private theorem union_eventually_eq_left_of_notMem
    {s t : Set E} (ht : IsClosed t) {x : E} (hxt : x ∉ t) :
    (s ∪ t : Set E) =ᶠ[𝓝 x] s := by
  filter_upwards [ht.isOpen_compl.mem_nhds hxt] with y hy
  change (y ∈ s ∪ t) = (y ∈ s)
  exact propext ⟨fun h => h.elim id (fun h' => (hy h').elim), Or.inl⟩

/-- Applied to two closed real-time slabs this says that a Taylor
series agreeing at the common time slice glues as a genuine C∞
function. The common derivative of each coefficient is itself
deduced by the within-derivative union lemma. -/
theorem contDiffOn_piecewise_of_closed_jet_agreement
    {s t : Set E} [DecidablePred (· ∈ s)] (hs : IsClosed s) (ht : IsClosed t)
    (hsd : UniqueDiffOn ℝ s) (htd : UniqueDiffOn ℝ t)
    (f g : E → F) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (hj : ∀ x ∈ s ∩ t, ∀ n,
      iteratedFDerivWithin ℝ n f s x = iteratedFDerivWithin ℝ n g t x) :
    ContDiffOn ℝ ∞ (s.piecewise f g) (s ∪ t) := by
  classical
  let p := ftaylorSeriesWithin ℝ f s
  let q := ftaylorSeriesWithin ℝ g t
  let P := s.piecewise p q
  let u := s.piecewise f g
  have hp : HasFTaylorSeriesUpToOn ∞ f p s := hf.ftaylorSeriesWithin hsd
  have hq : HasFTaylorSeriesUpToOn ∞ g q t := hg.ftaylorSeriesWithin htd
  have hPs : ∀ n : ℕ, EqOn (p · n) (P · n) s := fun n x hx => by
    change p x n = P x n
    exact congrArg (fun Q : FormalMultilinearSeries ℝ E F => Q n)
      (piecewise_eq_of_mem s p q hx).symm
  have hPt : ∀ n : ℕ, EqOn (q · n) (P · n) t := by
    intro n x hx
    change q x n = P x n
    by_cases hxs : x ∈ s
    · exact (hj x ⟨hxs,hx⟩ n).symm.trans (hPs n hxs)
    · exact congrArg (fun Q : FormalMultilinearSeries ℝ E F => Q n)
        (piecewise_eq_of_notMem s p q hxs).symm
  have hus : EqOn u f s := fun x hx => piecewise_eq_of_mem s f g hx
  have hut : EqOn u g t := by
    intro x hx
    by_cases hxs : x ∈ s
    · rw [show u x = f x from piecewise_eq_of_mem s f g hxs]
      simpa only [iteratedFDerivWithin_zero_apply] using
        congrArg (fun A : E [×0]→L[ℝ] F => A (fun i => Fin.elim0 i))
          (hj x ⟨hxs,hx⟩ 0)
    · exact piecewise_eq_of_notMem s f g hxs
  have hLs : HasFTaylorSeriesUpToOn ∞ u P s :=
    (hp.congr_series (fun n _ => hPs n)).congr hus
  have hRt : HasFTaylorSeriesUpToOn ∞ u P t :=
    (hq.congr_series (fun n _ => hPt n)).congr hut
  have hU : HasFTaylorSeriesUpToOn ∞ u P (s ∪ t) := by
    constructor
    · rintro x (hx|hx)
      · exact hLs.zero_eq x hx
      · exact hRt.zero_eq x hx
    · rintro n hn x (hx|hx)
      · by_cases hxt : x ∈ t
        · exact (hLs.fderivWithin n hn x hx).union (hRt.fderivWithin n hn x hxt)
        · exact (hasFDerivWithinAt_congr_set (union_eventually_eq_left_of_notMem ht hxt)).mpr
            (hLs.fderivWithin n hn x hx)
      · by_cases hxs : x ∈ s
        · exact (hLs.fderivWithin n hn x hxs).union (hRt.fderivWithin n hn x hx)
        · have he : (s ∪ t : Set E) =ᶠ[𝓝 x] t := by
            rw [union_comm]
            exact union_eventually_eq_left_of_notMem hs hxs
          exact (hasFDerivWithinAt_congr_set he).mpr (hRt.fderivWithin n hn x hx)
    · intro n hn
      exact (hLs.cont n hn).union_of_isClosed (hRt.cont n hn) hs ht
  change ContDiffOn ℝ ∞ u (s ∪ t)
  exact hU.contDiffOn

end CannasHarness.Smooth.Ch06ClosedTaylorGlue
