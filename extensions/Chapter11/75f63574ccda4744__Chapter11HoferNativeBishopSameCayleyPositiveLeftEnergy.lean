import CannasHarness.Chapter11HoferNativeC1StrictCutoffJetPositive

/-! The genuine nonzero limit jet of the same actual Bishop family
gives positive energy for one original strict cutoff on every
covered strict-left neighborhood of that center, with the already
verified finite original cap. No positivity of horizontal area alone. -/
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

theorem actual_native_bishop_same_Cayley_C1_limit_strict_cutoff_pos_near_actual_center
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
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
        fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS))
    (x : P) (hx : x∈ball p₁ ε₁∪ball p₂ ε₂) (hxL : x∈nativeHoferCRClosedLeft)
    (hNorm : (1/8:ℝ)≤‖fderiv ℝ g x‖) :

    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let U := (ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft
    let u₀ := fun y=>(Q y).2
    let a₀ := fun y=>(Q y).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    ∀ δ>0,
      let A := U∩ball x δ
      let e n := actualOpenDomainHoferEnergy α (nativeHoferBishopCayleyProjection F b ρ (σ n))
        (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) A
      let E₀ := ∫⁻ w in A,ENNReal.ofReal
        (nativeHoferC1TargetPullbackDensity α u₀ a₀ g strictHoferCutoff w) ∂volume
      (∃ z∈A,(1/16:ℝ)<‖fderiv ℝ g z‖ ∧
        0<nativeHoferC1TargetPullbackDensity α u₀ a₀ g strictHoferCutoff z) ∧
      0<E₀ ∧ E₀≤nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A ∧
      nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A≤liminf e atTop ∧ liminf e atTop≤cap ∧ cap<(∞:ℝ≥0∞) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let V := ball p₁ ε₁∪ball p₂ ε₂
  let U := V∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  have hV : IsOpen V := isOpen_ball.union isOpen_ball
  have hU : IsOpen U := hV.inter native_hofer_CR_open_left_isOpen
  obtain ⟨hQ,hBack⟩ := hChart
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hg : ContDiffOn ℝ 1 g V := hC.actual_union_c1
  have hGU : MapsTo g U Q.source := fun _ hz=>hK' (hz.1.elim
    (fun hy=>hC.first.values_in_range (ball_subset_closedBall hy))
    (fun hy=>hC.second.values_in_range (ball_subset_closedBall hy)))
  obtain ⟨hu,ha,hCR⟩ := actual_native_hofer_C1_left_limit_lifts_original_CR α R hR J hJ₀ anchor ι height p q
    hQ g hU inter_subset_right (hg.mono inter_subset_left) hGU hLimitCR
  have hJ' (p : M) (v : E) (h : Form.eval₁ α p v=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v) := by
    by_cases hv : v=0
    · rw [hv,map_zero]
      let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
      change 0≤B ![0,0]
      exact (B.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)).ge
    · exact (hJP p v h hv).le
  obtain ⟨_,hFin,hEnergy⟩ := actual_native_bishop_same_Cayley_C1_limit_local_left_Hofer_energy
    F hr hα hR hJ₀ hJ₂ hJ' hV₀ hι hK hKV b ρ hρ anchor height p q ⟨hQ,hBack⟩
    p₁ p₂ ε₁ ε₂ K' N hK' σ g D hC hImg hLimitCR
  dsimp only
  intro δ hδ
  let A := U∩ball x δ
  have hA : IsOpen A := hU.inter isOpen_ball
  have hAU : A⊆U := inter_subset_left
  have hm : (1/16:ℝ)<‖fderiv ℝ g x‖ := (show (1/16:ℝ)<1/8 by norm_num).trans_le hNorm
  obtain ⟨z,hz,hzD⟩ := native_hofer_C1_lower_true_derivative_enters_open_left g hV hg x hx hxL (1/16) hm hδ
  have hD₀ : fderiv ℝ g z≠0 := by
    intro he
    rw [he,norm_zero] at hzD
    norm_num at hzD
  have hzU : z∈U := hAU hz
  have hAD := ((ha z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hUD := ((hu z hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero
  have hNZ := native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets Q hBack g hU hGU z hzU hAD hUD hD₀
  have hGd := ((hg z hzU.1).contDiffAt (hV.mem_nhds hzU.1)).differentiableAt one_ne_zero
  have hP := native_hofer_C1_strict_cutoff_true_density_positive_at_nonzero_original_jets α hα R hR J
    u₀ a₀ Q.open_source hu₀ ha₀ g z hGd (hGU hzU) (hCR z hzU) hJP hNZ
  have hi := native_hofer_C1_true_cutoff_positive_local_lintegral α hα u₀ a₀ Q.open_source hu₀ ha₀ g
    hA (hg.mono (fun _ hv=>(hAU hv).1)) (hGU.mono_left hAU) z hz strictHoferCutoff hP
  have hS := le_iSup (fun c : AdmissibleHoferCutoff=>∫⁻ w in A,ENNReal.ofReal
    (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c w) ∂volume) strictHoferCutoff
  obtain ⟨hL,hH⟩ := hEnergy A hA.measurableSet hAU
  exact ⟨⟨z,hz,hzD,hP⟩,hi,hS,hL,hH,hFin⟩

#print axioms actual_native_bishop_same_Cayley_C1_limit_strict_cutoff_pos_near_actual_center
end CannasHarness.Smooth.Ch11HoferNativeBoundary
