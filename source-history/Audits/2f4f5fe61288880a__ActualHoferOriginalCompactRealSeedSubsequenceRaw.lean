import CannasHarness.Chapter11HoferNativeBishopCayleyRegularSeedJetCriterion

/-! A fixed original seam, genuinely embedded compact K, and the
literal original tangential filling jets. Refine the already chosen
original sequence, and under a tested lower contact bound choose
an actual regular chart and strict original tail for any buffer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Metric Function Filter Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferOriginalCompactRealSeedSubsequenceRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_original_compact_fixed_seam_subsequence_has_small_regular_chart_seed
    (he : Module.finrank ℝ E=3)
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (z : P) (hz : z.1=0)
    (hK : IsCompact K) (hEmb : Topology.IsEmbedding (fun k : K=>ι (k : P)))
    (μ : ℕ→ℕ) (hμ : StrictMono μ)
    (anchor : M) (height : ℝ) {U : Set P} (hU : IsOpen U) (hKU : K⊆U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hImm : ∀ c∈K,Injective (mfderiv IP IE ι c))
    (hAmb : ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α X J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source)
    (η L : ℝ) (hη : 0<η) (hL : 0<L)
    (hJet : let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      ∀ᶠ n in atTop,
        let k := F.filling (μ n) (T (μ n) z)
        let w := fderiv ℝ (fun x=>F.filling (μ n) (T (μ n) x)) z (0,1)
        ‖w‖≤L ∧ η≤|Form.eval₁ α (ι k) (mfderiv IP IE ι k w)|) :
    let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let k n := F.filling n (T n z)
    let y n := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
    ∃ (τ : ℕ→ℕ) (c : P),StrictMono τ ∧ StrictMono (μ∘τ) ∧ c∈K ∧
      Tendsto (fun n=>k (μ (τ n))) atTop (𝓝[K] c) ∧
      Tendsto (fun n=>y (μ (τ n))) atTop (𝓝 (height,ι c)) ∧
      (∃ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)≠0) ∧
      ∃ s a δ : ℝ,0<s ∧ 0<a ∧
        ∃ q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height c)
            (nativeHoferChartAdaptedMatrix α X J anchor ι height c) s a,
        let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
        Q.source=ball (0:W) s ∧ 0<δ ∧ δ<s ∧ closedBall (0:W) δ⊆Q.source ∧
        Tendsto (fun n=>Q.symm (y (μ (τ n)))) atTop (𝓝 (0:W)) ∧
        ∀ d : ℝ,0<d→d<δ→∃ n₀ : ℕ,
          StrictMono (fun n=>μ (τ (n+n₀))) ∧ ∀ n,
            let j := μ (τ (n+n₀))
            y j∈Q.target ∧ ‖Q.symm (y j)‖≤d ∧ Q.symm (y j)=(k j-c,0) := by
  have hιK : ContinuousOn ι K := continuousOn_iff_continuous_restrict.mpr hEmb.continuous
  have hInj : InjOn ι K := by
    intro x hx w hw h
    exact congrArg Subtype.val (hEmb.injective (a₁:=⟨x,hx⟩) (a₂:=⟨w,hw⟩) h)
  obtain ⟨τ,c,hτ,hσ,hc,_,hLim,hY⟩ := actual_native_bishop_Cayley_compact_filling_seed_strict_refinement
    F hr b ρ hρ z hz height hK hιK μ hμ
  have hJet' := hτ.tendsto_atTop.eventually hJet
  obtain ⟨_,hReg⟩ := actual_native_bishop_Cayley_detect_regular_seed_from_true_tangential_jet F hα
    b ρ z (μ∘τ) c hU hι hKU hc hLim η L hη hL hJet'
  obtain ⟨s,a,δ,hs,ha,q,hSource,_,_,_,hEx,hZero,hEv⟩ :=
    actual_native_bishop_Cayley_regular_seed_has_aligned_excluding_chart he F hr hα hX hJ₀ hJ₂
      b ρ hρ z hz (μ∘τ) c hLim hc hK hInj hιK anchor height hU hι hMap (hImm c hc) hReg hAmb
  refine ⟨τ,c,hτ,hσ,hc,hLim,hY,hReg.2,s,a,δ,hs,ha,q,hSource,hEx.radius_pos,hEx.radius_lt,hEx.inside_source,
    hZero,?_⟩
  intro d hd hδ
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hEv d hd hδ)
  refine ⟨n₀,fun m n h=>hσ (Nat.add_lt_add_right h _),fun n=>?_⟩
  obtain ⟨hY',hN',hE'⟩ := hn₀ (n+n₀) (Nat.le_add_left _ _)
  exact ⟨hY',hN'.le,hE'⟩

#print axioms actual_same_original_compact_fixed_seam_subsequence_has_small_regular_chart_seed
end ActualHoferOriginalCompactRealSeedSubsequenceRaw
