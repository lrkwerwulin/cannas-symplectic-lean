import CannasHarness.CodexAIGCChapter30NativeMoserPicardRecognition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localization of smooth IVP recognition to a genuine open chart
in a finite-dimensional real model space. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Topology
open Set Filter

namespace CannasHarness.Smooth.Ch30NativeMoser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual smooth extension of a locally given vector field near an
interior point. The proof uses a genuine smooth bump and is identically
zero off its closed support. -/
theorem nativeChartVector_smoothExtension (f : E → E) (G : Set E)
    (hG : IsOpen G) (hf : ContDiffOn ℝ ∞ f G) (x₀ : E) (hx : x₀ ∈ G) :
    ∃ r > (0:ℝ), ∃ f' : C(E,E), ContDiff ℝ ∞ f' ∧
      EqOn f' f (Metric.closedBall x₀ r) := by
  obtain ⟨δ,hδ,hδG⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hx)
  let c : ContDiffBump x₀ := ⟨δ/4,δ/2,by linarith,by linarith⟩
  have hc : Metric.closedBall x₀ c.rOut ⊆ G := by
    intro y hy
    apply hδG
    change dist y x₀ < δ
    have h := Metric.mem_closedBall.mp hy
    change dist y x₀ ≤ δ/2 at h
    linarith only [h,hδ]
  let w : E → E := fun y => c y • f y
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ G
    · exact c.contDiffAt.smul ((hf y hy).contDiffAt (hG.mem_nhds hy))
    · have hy' : y ∈ (Metric.closedBall x₀ c.rOut)ᶜ := fun hz => hy (hc hz)
      apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
      change z ∉ Metric.closedBall x₀ c.rOut at hz
      have hdist : c.rOut ≤ dist z x₀ := (lt_of_not_ge fun h => hz (Metric.mem_closedBall.mpr h)).le
      change c z • f z = 0
      rw [c.zero_of_le_dist hdist,zero_smul]
  let W : C(E,E) := ⟨w,hw.continuous⟩
  exact ⟨c.rIn,c.rIn_pos,W,hw,fun y hy => by
    change c y • f y = f y
    rw [c.one_of_mem_closedBall hy,one_smul]⟩

/-- An actual continuous IVP of a vector field defined smoothly only
on an open chart inherits the genuine joint C-infinity germ near the
initial phase. Its vector is not assumed to admit a given extension. -/
theorem nativeChartActualContinuousIVPGerm_contDiffAt (f : E → E) (G : Set E)
    (hG : IsOpen G) (hf : ContDiffOn ℝ ∞ f G) (Φ : E × ℝ → E)
    (x₀ : E) (hx : x₀ ∈ G) (hΦ : ContinuousAt Φ (x₀,0))
    (hsol : ∀ᶠ p in 𝓝 (x₀,(0:ℝ)), Φ (p.1,0) = p.1 ∧
      ∀ t ∈ Set.uIcc (0:ℝ) p.2,
        HasDerivAt (fun s => Φ (p.1,s)) (f (Φ (p.1,t))) t) :
    ContDiffAt ℝ ∞ Φ (x₀,0) := by
  obtain ⟨r,hr,w,hw,hew⟩ := nativeChartVector_smoothExtension f G hG hf x₀ hx
  have hΦ₀ : Φ (x₀,0) = x₀ := hsol.self_of_nhds.1
  have hm : Φ ⁻¹' Metric.ball x₀ r ∈ 𝓝 (x₀,(0:ℝ)) := by
    apply hΦ
    rw [hΦ₀]
    exact Metric.ball_mem_nhds _ hr
  obtain ⟨δ,hδ,hδm⟩ := Metric.mem_nhds_iff.mp hm
  apply nativeActualContinuousIVPGerm_contDiffAt w hw Φ x₀ hΦ
  filter_upwards [hsol,Metric.ball_mem_nhds (x₀,(0:ℝ)) hδ] with p hp hnear
  refine ⟨hp.1,?_⟩
  intro t ht
  have habs : |t| ≤ |p.2| := by
    by_cases h : 0 ≤ p.2
    · rw [Set.uIcc_of_le h] at ht
      rw [abs_of_nonneg h,abs_of_nonneg ht.1]
      exact ht.2
    · have h' : p.2 ≤ 0 := le_of_not_ge h
      rw [Set.uIcc_of_ge h'] at ht
      rw [abs_of_nonpos h',abs_of_nonpos ht.2]
      exact neg_le_neg ht.1
  have hdist : dist (p.1,t) (x₀,0) ≤ dist p (x₀,0) := by
    simp only [Prod.dist_eq]
    apply max_le_max le_rfl
    simpa only [Real.dist_eq,sub_zero] using habs
  have htb : (p.1,t) ∈ Metric.ball (x₀,(0:ℝ)) δ :=
    Metric.mem_ball.mpr (hdist.trans_lt (Metric.mem_ball.mp hnear))
  have hmem : Φ (p.1,t) ∈ Metric.closedBall x₀ r :=
    Metric.ball_subset_closedBall (hδm htb)
  rw [hew hmem]
  exact hp.2 t ht

end CannasHarness.Smooth.Ch30NativeMoser
