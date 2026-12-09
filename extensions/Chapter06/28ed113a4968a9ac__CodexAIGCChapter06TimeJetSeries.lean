import CannasHarness.CodexAIGCChapter06TimeJetRescaling
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Compactly supported endpoint series with anisotropic rescaling

Each smooth product-space term carries its prescribed normal degree.
One time magnification per term suffices for uniform convergence in
every joint Fréchet derivative. The low derivatives of the terms
gain a small factor, and only finitely many early degrees are excluded
from each smallness bound. All actual derivative series are summable.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff BigOperators

namespace CannasHarness.Smooth.Ch06TimeJetSeries

open Ch06TimeJetRescaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem deriv_bound (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  have hb : BddAbove (range fun z => ‖iteratedFDeriv ℝ k f z‖) :=
    (hf.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm.bddAbove_range_of_hasCompactSupport
        (HasCompactSupport.comp_left (hc.iteratedFDeriv k) norm_zero)
  obtain ⟨C,hC⟩ := hb
  exact ⟨max 1 C, le_max_left _ _, fun z => (hC (mem_range_self z)).trans (le_max_right _ _)⟩

private theorem scaled_smooth (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (μ : ℝ) : ContDiff ℝ ∞ (scaledTimeTerm n μ f) :=
  (hf.comp (dilateTime (E := E) μ).contDiff).const_smul _

private theorem scaled_compact {f : ℝ × E → F} (hf : HasCompactSupport f)
    (n : ℕ) {μ : ℝ} (hμ : 1 ≤ μ) : HasCompactSupport (scaledTimeTerm n μ f) := by
  let e : (ℝ × E) ≃ₜ (ℝ × E) :=
    (Homeomorph.mulLeft₀ μ (ne_of_gt (zero_lt_one.trans_le hμ))).prodCongr (Homeomorph.refl E)
  change HasCompactSupport ((μ ^ n)⁻¹ • (f ∘ e))
  exact (hf.comp_homeomorph e).smul_left

/-- For compactly supported smooth terms on the real-time product, some
positive magnifications give an actual joint C∞ sum. For every order
the derivative is the sum of the actual derivatives; in particular
evaluation on pure time directions can be done termwise, without
positivity restrictions on the derivative or on the vectors. -/
theorem exists_smooth_rescaled_series [CompleteSpace F]
    (f : ℕ → ℝ × E → F)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n)) :
    ∃ μ : ℕ → ℝ, (∀ n, 1 ≤ μ n) ∧
      ContDiff ℝ ∞ (fun z => ∑' n, scaledTimeTerm n (μ n) (f n) z) ∧
      ∀ k z,
        (Summable fun n => iteratedFDeriv ℝ k (scaledTimeTerm n (μ n) (f n)) z) ∧
        iteratedFDeriv ℝ k (fun q => ∑' n, scaledTimeTerm n (μ n) (f n) q) z =
          ∑' n, iteratedFDeriv ℝ k (scaledTimeTerm n (μ n) (f n)) z := by
  classical
  choose C hCpos hC using fun n k => deriv_bound (f n) (hf n) (hc n) k
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hδpos : ∀ n, 0 < δ n := fun n => pow_pos (by norm_num) n
  have hδ : Summable δ := summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  let B : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, C n k
  let μ : ℕ → ℝ := fun n => max 1 (B n / δ n)
  have hμ : ∀ n, 1 ≤ μ n := fun _ => le_max_left _ _
  let g : ℕ → ℝ × E → F := fun n => scaledTimeTerm n (μ n) (f n)
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n => scaled_smooth (f n) (hf n) n (μ n)
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => scaled_compact (hc n) n (hμ n)
  have hTail : ∀ k n, k < n → ∀ z, ‖iteratedFDeriv ℝ k (g n) z‖ ≤ δ n := by
    intro k n hkn z
    have hB : C n k ≤ B n :=
      Finset.single_le_sum (f := C n) (fun i _ => zero_le_one.trans (hCpos n i))
        (Finset.mem_range.2 hkn)
    have hμB : B n ≤ δ n * μ n := by
      rw [mul_comm]
      exact (div_le_iff₀ (hδpos n)).mp (le_max_right 1 (B n / δ n))
    have hμpos : 0 < μ n := zero_lt_one.trans_le (hμ n)
    exact (scaledTimeTerm_lower_derivative_bound hkn (hμ n)
      (zero_le_one.trans (hCpos n k)) (f n) (hf n) (hC n k) z).trans
      ((div_le_iff₀ hμpos).mpr (hB.trans hμB))
  choose A _hApos hA using fun n k => deriv_bound (g n) (hg n) (hgc n) k
  let v : ℕ → ℕ → ℝ := fun k n => if k < n then δ n else A n k
  have hv : ∀ k, Summable (v k) := by
    intro k
    apply hδ.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_atTop.mpr ⟨k+1, fun n hn => (if_pos (by omega : k < n)).symm⟩
  have hb : ∀ k n z, ‖iteratedFDeriv ℝ k (g n) z‖ ≤ v k n := by
    intro k n z
    by_cases h : k < n
    · simpa only [v,if_pos h] using hTail k n h z
    · simpa only [v,if_neg h] using hA n k z
  refine ⟨μ,hμ,contDiff_tsum hg (fun k _ => hv k) (fun k n z _ => hb k n z),?_⟩
  intro k z
  exact ⟨Summable.of_norm_bounded (hv k) (fun n => hb k n z),
    iteratedFDeriv_tsum_apply hg (fun j _ => hv j) (fun j n q _ => hb j n q)
      (by simp) z⟩

end CannasHarness.Smooth.Ch06TimeJetSeries
