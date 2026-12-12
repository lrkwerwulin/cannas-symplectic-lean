import CannasHarness.Chapter11HoferNativeC1OriginalLocalDensitySign

/-! Genuine local Hofer energy of the already extracted C¹ limit of
the actual Bishop disks in one unchanged target chart. Only the true
open left part of the finite fixed-window union is used. A measurable
subset is integrated once, including on overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
local notation "L" => P→L[ℝ]W
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_C1_limit_local_left_Hofer_energy
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target)
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (K' : Set W) (N : NNReal)
    (hK' : K'⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ K' N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := (ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft
      ∀ n z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)∈Q.target)
    (hLimitCR : let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft,
        fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let U := (ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft
    let u₀ := fun y=> (Q y).2
    let a₀ := fun y=> (Q y).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    (∀ z∈U,∀ c : AdmissibleHoferCutoff,0≤nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) ∧
    cap<(∞:ℝ≥0∞) ∧ ∀ A : Set P,MeasurableSet A→A⊆U→
      let e n := actualOpenDomainHoferEnergy α (nativeHoferBishopCayleyProjection F b ρ (σ n))
        (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) A
      nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A≤liminf e atTop ∧ liminf e atTop≤cap := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let V := ball p₁ ε₁∪ball p₂ ε₂
  let U := V∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let u := fun n=>nativeHoferBishopCayleyProjection F b ρ (σ n)
  let a := fun n=>nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v (σ n))
  let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
  have hU : IsOpen U := (isOpen_ball.union isOpen_ball).inter native_hofer_CR_open_left_isOpen
  have hCls : V⊆closedBall p₁ ε₁∪closedBall p₂ ε₂ :=
    fun _ hz=>hz.elim (fun hy=>Or.inl (ball_subset_closedBall hy)) (fun hy=>Or.inr (ball_subset_closedBall hy))
  obtain ⟨hQ,hBack⟩ := hChart
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hg : ContDiffOn ℝ 1 g U := hC.actual_union_c1.mono inter_subset_left
  have hG : MapsTo g U Q.source := fun _ hz=>hK' (hz.1.elim
    (fun hy=>hC.first.values_in_range (ball_subset_closedBall hy))
    (fun hy=>hC.second.values_in_range (ball_subset_closedBall hy)))
  obtain ⟨_,_,hCR⟩ := actual_native_hofer_C1_left_limit_lifts_original_CR α R hR J hJ₀ anchor ι height p q
    hQ g hU inter_subset_right hg hG hLimitCR
  have hNonneg (z : P) (hz : z∈U) (c : AdmissibleHoferCutoff) :
      0≤nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z :=
    native_hofer_C1_genuine_cutoff_nonnegative_on_original_CR α hα R hR J hJP u₀ a₀ Q.open_source hu₀ ha₀
      g c z (((hg z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) (hG hz) (hCR z hz)
  have hNative (n : ℕ) : ContMDiffOn IP IE ∞ (u n) U ∧ ContDiffOn ℝ ∞ (a n) U := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ (σ n)
    have hs : U⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz.2).le
    exact ⟨hu.mono hs,ha.mono hs⟩
  have hLeft (n : ℕ) : EqOn (f n) (fun z=>Q.symm (a n z,u n z)) U := by
    intro z hz
    exact native_hofer_even_odd_left _ (show z∈nativeHoferCRClosedLeft from (show z.1<0 from hz.2).le)
  have hF (n : ℕ) : ContDiffOn ℝ 1 (f n) U := by
    have hLift : ContMDiffOn IP IC ∞ (fun z=>(a n z,u n z)) U :=
      (hNative n).2.contMDiffOn.prodMk (hNative n).1
    have hw : ContDiffOn ℝ ∞ (fun z=>Q.symm (a n z,u n z)) U :=
      (hBack.comp hLift (fun z hz=>hImg n z hz)).contDiffOn
    exact (hw.of_le (by simp)).congr (fun z hz=>hLeft n hz)
  have hFIm (n : ℕ) : MapsTo (f n) U Q.source := by
    intro z hz
    rw [hLeft n hz]
    exact Q.map_target (hImg n z hz)
  have hNativeLift (n : ℕ) (z : P) (hz : z∈U) : Q (f n z)=(a n z,u n z) := by
    rw [hLeft n hz]
    exact Q.right_inv (hImg n z hz)
  have hZ (z : P) (hz : z∈U) : Tendsto (fun n=>f n z) atTop (𝓝 (g z)) :=
    hC.one_value_limit.tendsto_at (hCls hz.1)
  have hD (z : P) (hz : z∈U) : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)) := by
    rw [(hC.actual_union_derivative z hz.1).fderiv]
    exact hC.one_derivative_limit.tendsto_at (hCls hz.1)
  obtain ⟨hFin,hFamily⟩ := actual_native_bishop_Cayley_fixed_height_trace_CR_energy F hr b ρ height hρ
    hα hR hJ₂ hJP hV₀ hι hK hKV
  refine ⟨hNonneg,hFin,?_⟩
  intro A hA hAU
  have hEq (n : ℕ) : nativeHoferC1TargetPullbackEnergy α u₀ a₀ (f n) A=actualOpenDomainHoferEnergy α (u n) (a n) A :=
    native_hofer_C1_cutoff_energy_eq_original_smooth_on_window α hα u₀ a₀ Q.open_source hu₀ ha₀
      (f n) (u n) (a n) hU (hF n) (hFIm n) (hNative n).1 (hNative n).2
      (fun z hz=>congrArg Prod.snd (hNativeLift n z hz))
      (fun z hz=>congrArg Prod.fst (hNativeLift n z hz)) hA hAU
  have hFatou := actual_native_hofer_C1_fixed_domain_energy_liminf α hα u₀ a₀ Q.open_source hu₀ ha₀ f g
    hU hA hAU hF hFIm hG hZ hD
  have hFn : (fun n=>nativeHoferC1TargetPullbackEnergy α u₀ a₀ (f n) A)=
      fun n=>actualOpenDomainHoferEnergy α (u n) (a n) A := funext hEq
  rw [hFn] at hFatou
  have hA' : A⊆{z : P|z.1<0} := fun z hz=>(hAU hz).2
  refine ⟨hFatou,?_⟩
  exact (liminf_le_liminf (Eventually.of_forall (fun n=>(hFamily (σ n)).2.2.2 A hA'))).trans_eq
    (liminf_const cap : liminf (fun _ : ℕ=>cap) atTop=cap)

#print axioms actual_native_bishop_same_Cayley_C1_limit_local_left_Hofer_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
