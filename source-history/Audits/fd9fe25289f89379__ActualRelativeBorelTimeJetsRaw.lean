import CannasHarness.Chapter07ActualCompactRelativeTimeJets
import CannasHarness.Chapter07ActualParametricBorelRealization

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff
open CannasHarness.Chapter07ActualCompactRelativeTimeJets
open CannasHarness.Chapter07ActualParametricBorelRealization

/-- Start with actual relative compactly spatial-supported input. For
ANY original time, both endpoints included, there is one joint globally
smooth model function whose true time derivatives at zero realize every
actual original within-time jet at that chosen time. -/
theorem ActualRelativeBorelTimeJetsRaw
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]
    (F : ℝ×E→V) (K : Set E) (hK : IsCompact K)
    (hF : ContDiffOn ℝ ∞ F ((Icc (0:ℝ) 1)×ˢuniv))
    (hS : ∀ t∈Icc (0:ℝ) 1,∀x∉K,F (t,x)=0) {t₀ : ℝ} (ht : t₀∈Icc (0:ℝ) 1) :
    ∃ G : ℝ×E→V,ContDiff ℝ ∞ G ∧
      ∀ (n : ℕ) (x : E),iteratedDeriv n (fun t=>G (t,x)) 0=
        actualRelativeTimeJet (Icc (0:ℝ) 1) F n (t₀,x) := by
  let a : ℕ→E→V := fun n x=>actualRelativeTimeJet (Icc (0:ℝ) 1) F n (t₀,x)
  have hD : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := by
    apply uniqueDiffOn_convex (convex_Icc 0 1)
    rw [interior_Icc]
    exact ⟨1/2,by norm_num⟩
  have h (n : ℕ) : ContDiff ℝ ∞ (a n)∧HasCompactSupport (a n) :=
    let j := actualRelativeTimeJet_spatial_smooth_compact hD hK hF hS n ht
    ⟨j.1,j.2.1⟩
  exact actual_parametric_borel_exact_timeJets a (fun n=>(h n).1) (fun n=>(h n).2)

#print axioms ActualRelativeBorelTimeJetsRaw
