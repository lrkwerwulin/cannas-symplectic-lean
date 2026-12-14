import CannasHarness.Chapter11HoferNativeBishopSelectedZeroDepthJetAtOrigin

/-! The real zero-depth limit is precisely the seam origin. Restrict
the original fixed C1 window to an actual smaller ball there,
without changing any curve, chart, or original subsequence. The
actual seam dichotomy then applies to the surviving full jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 38500000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_selected_zero_depth_forces_its_real_origin_seam_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ y v,Form.eval₁ α y v=0→Form.eval₁ α y (J y v)=0)
    (hJ₂ : ∀ y v,Form.eval₁ α y v=0→J y (J y v)=-v)
    (hJ : ∀ y v,Form.eval₁ α y v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) y v (J y v))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (S : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
        (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (w₀ : P) (γ : ℝ) (hOrigin : (0:P)∈ball w₀ γ)
    (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      let v := nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale
      NativeHoferCRFixedWindowC1Limit w₀ γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      ∀ n z,z∈ball w₀ γ∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) z,
        nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (hDepth : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop (𝓝 0)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun z=>(Q (g z)).1
    let u := fun z=>(Q (g z)).2
    let H := fun z=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) z domainS domainT
    StrictMono (fun n=>σ n+S.tail) ∧ (1/2:ℝ)≤‖fderiv ℝ g 0‖ ∧
    (∀ n,nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))∈nativeHoferCROpenLeft) ∧
    0<fderiv ℝ a 0 domainS ∧
    ∃ δ>0,closedBall (0:P) δ⊆ball w₀ γ ∧
      (∀ᶠ n in atTop,nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))∈
        ball (0:P) δ∩nativeHoferCROpenLeft) ∧
      (∃ η>0,∀ᶠ n in atTop,
        let j := σ n
        let m := j+S.tail
        let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir (S.center j))
        η≤fderiv ℝ (fun z=>F.height m (T z)-(F.boundaryHeight m-height)) 0 domainS ∧
        η/(S.scale j)≤nativeHoferOriginalOutwardHeightJet r (F.height m) (T 0)) ∧
      ((0<H 0 ∧ ∃ z∈ball (0:P) δ∩nativeHoferCROpenLeft,0<H z) ∨
        (H 0=0 ∧ mfderiv IP IE u (0:P) domainS=0 ∧
          mfderiv IP IE u (0:P) domainT=(fderiv ℝ a 0 domainS) • (show E from X.atPoint (u 0)))) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
  let F' := F.reindex (fun n=>n+S.tail)
  let a := fun z=>(Q (g z)).1
  let u := fun z=>(Q (g z)).2
  let f := fun n=>nativeHoferEvenOddExtension
    (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale n)
  let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))
  obtain ⟨hQ,hBack,hB⟩ := hChart
  obtain ⟨hσ,hZ,hActual,_hOldWin,hNorm⟩ :=
    actual_native_bishop_same_selected_zero_depth_jet_at_true_seam_origin F hr height Q hBack
      S w₀ γ hOrigin C N σ g D hLim (fun n z hz=>(hCore n z hz).1) hDepth
  obtain ⟨δ,hδ,hSmall⟩ := native_hofer_fixed_window_contains_small_actual_seam_closed_ball w₀ γ hOrigin
  let V := ball (0:P) δ
  let U := V∩nativeHoferCROpenLeft
  have hV : IsOpen V := isOpen_ball
  have hU : IsOpen U := hV.inter native_hofer_CR_open_left_isOpen
  have h₀ : (0:P)∈V := mem_ball_self hδ
  have hSmallLim : NativeHoferCRFixedWindowC1Limit 0 δ C N f σ g D :=
    hLim.restrict_to_true_closed_subwindow hSmall
  have hStay : ∀ᶠ n in atTop,Z n∈U :=
    (hZ.eventually (hV.mem_nhds h₀)).mono (fun n hn=>⟨hn,(hActual n).1⟩)
  have hSmallCore (n : ℕ) (z : P) (hz : z∈U) :
      let y := (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) z,
        nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) z)
      y∈Q.target ∧ Q.symm y∈C :=
    hCore n z ⟨hSmall (ball_subset_closedBall hz.1),hz.2⟩
  obtain ⟨hu₁,ha₁,hCR⟩ := actual_native_bishop_same_fixed_Cayley_C1_limit_solves_original_strict_left_CR
    F' hr hX hJ₀ hJ₂ S.center S.scale S.scale_pos height anchor p q ⟨hQ,hB⟩ 0 δ C N hCQ
    σ g D hSmallLim (fun n z hz=>(hSmallCore n z hz).1)
  have hG : MapsTo g V Q.source :=
    fun _ hz=>hCQ (hSmallLim.values_in_range (ball_subset_closedBall hz))
  have hLeft (z : P) (hz : z∈U) :
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS) := by
    have hUdiff := ((hu₁ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
    have hAdiff := ((ha₁ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have hTarget : (a z,u z)∈Q.target := Q.map_source (hG hz.1)
    have hEq := (actual_native_hofer_smooth_aligned_chart_CR_iff α X hX J hJ₀
      anchor ι height p q u a z hUdiff hAdiff hTarget).mp (hCR z hz)
    let v := fun w=>Q.symm (a w,u w)
    have hvg : v=ᶠ[𝓝 z] g := mem_of_superset (hV.mem_nhds hz.1) (fun w hw=>Q.left_inv (hG hw))
    change fderiv ℝ v z domainT=B (v z) (fderiv ℝ v z domainS) at hEq
    rw [hvg.fderiv_eq,hvg.eq_of_nhds] at hEq
    have hBc : nativeHoferCRSharedReflectedCoefficient B g z=B (g z) :=
      native_hofer_variable_coefficient_left _ (show z.1≤0 from (show z.1<0 from hz.2).le)
    rw [hBc]
    exact hEq
  have hLift : ContMDiffOn IP IC 1 (Q∘g) V :=
    (hQ.of_le (by simp)).comp hSmallLim.c1.contMDiffOn hG
  have hu : ContMDiffOn IP IE 1 u V := contMDiff_snd.comp_contMDiffOn hLift
  have ha : ContDiffOn ℝ 1 a V := (contMDiff_fst.comp_contMDiffOn hLift).contDiffOn
  have hNZ : fderiv ℝ g 0≠0 := by
    intro hZ₀
    rw [hZ₀,norm_zero] at hNorm
    norm_num at hNorm
  have hFull := native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets Q hBack g hV hG 0 h₀
    (((ha _ h₀).contDiffAt (hV.mem_nhds h₀)).differentiableAt one_ne_zero)
    (((hu _ h₀).contMDiffAt (hV.mem_nhds h₀)).mdifferentiableAt one_ne_zero) hNZ
  obtain ⟨hA,hGap,hAlt⟩ :=
    actual_native_bishop_same_Cayley_nonzero_fixed_seam_jet_forces_signed_outward_gap F'
      hr hα hX hJ₀ hJ S.center S.scale S.scale_pos S.scale_zero height anchor p q ⟨hQ,hBack,hB⟩
      0 rfl δ hδ C N hC hCQ σ g D hSmallLim hSmallCore hLeft hFull
  refine ⟨hσ,hNorm,fun n=>(hActual n).1,hA,δ,hδ,hSmall,hStay,hGap,?_⟩
  exact hAlt.elim (fun h=>Or.inl ⟨h.2.1,h.2.2.1⟩) (fun h=>Or.inr ⟨h.2.1,h.1,h.2.2⟩)

#print axioms actual_native_bishop_same_selected_zero_depth_forces_its_real_origin_seam_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
