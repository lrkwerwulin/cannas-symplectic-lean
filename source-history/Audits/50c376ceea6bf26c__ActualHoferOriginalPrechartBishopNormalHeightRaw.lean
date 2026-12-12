import CannasHarness.Chapter11HoferNativeBishopCayleyPrechartHeightGapRegularity

/-! Literal signed equation for the same original maps and axes
(1,0),(0,1), and an actual regular original seed subsequence under
a positive signed prechart height lower bound and bounded filling
tangent. No target chart, reflected map, or extended CR premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Metric Function Filter Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferOriginalPrechartBishopNormalHeightRaw
local notation "P" => ℝ×ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_Bishop_seam_normal_height_eq_and_positive_gap_gives_regular_cluster
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (z : P) (hz : z.1=0)
    (hK : IsCompact K) (μ : ℕ→ℕ) (hμ : StrictMono μ)
    {V : Set P} (hV : IsOpen V) (hKV : K⊆V) (hι : ContMDiffOn IP IE ∞ ι V) :
    let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let a n := fun x=>F.height n (T n x)-(F.boundaryHeight n-height)
    let u n := fun x=>F.projection n (T n x)
    let k n := fun x=>F.filling n (T n x)
    let w n := fderiv ℝ (k n) z (0,1)
    (∀ n,mfderiv IP IE (u n) z (0,1)=mfderiv IP IE ι (k n z) (w n) ∧
      fderiv ℝ (a n) z (1,0)=Form.eval₁ α (ι (k n z)) (mfderiv IP IE ι (k n z) (w n))) ∧
    ∀ η L : ℝ,0<η→0<L→
      (∀ᶠ n in atTop,‖w (μ n)‖≤L ∧ η≤fderiv ℝ (a (μ n)) z (1,0))→
      ∃ (τ : ℕ→ℕ) (c : P),StrictMono τ ∧ StrictMono (μ∘τ) ∧ c∈K ∧
        Tendsto (fun n=>k (μ (τ n)) z) atTop (𝓝[K] c) ∧
        Tendsto (fun n=>(a (μ (τ n)) z,u (μ (τ n)) z)) atTop (𝓝 (height,ι c)) ∧
        η/(2*L)≤nativeCharacteristicColumnMax α ι c ∧
        (∃ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)≠0) := by
  refine ⟨fun n=>actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
    F hr hα hX hJ₂ b ρ hρ height n z hz hV hι hKV,?_⟩
  intro η L hη hL hGap
  have hcι : ContinuousOn ι K := hι.continuousOn.mono hKV
  obtain ⟨τ,c,hτ,hσ,hc,_,hLim,hTarget⟩ := actual_native_bishop_Cayley_compact_filling_seed_strict_refinement
    F hr b ρ hρ z hz height hK hcι μ hμ
  have hGap' := hτ.tendsto_atTop.eventually hGap
  obtain ⟨hMargin,hReg⟩ := actual_native_bishop_Cayley_regular_seed_from_prechart_normal_height_gap
    F hr hα hX hJ₂ b ρ hρ z hz height (μ∘τ) c hV hι hKV hc hLim η L hη hL
      (hGap'.mono (fun _ h=>⟨h.1,h.2.trans (le_abs_self _)⟩))
  exact ⟨τ,c,hτ,hσ,hc,hLim,hTarget,hMargin,hReg.2⟩

#print axioms actual_original_Bishop_seam_normal_height_eq_and_positive_gap_gives_regular_cluster
end ActualHoferOriginalPrechartBishopNormalHeightRaw
