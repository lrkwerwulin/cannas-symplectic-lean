import CannasHarness.Chapter11HoferNativeSeamReebTransverseHorizontal

/-! The unchanged actual C¹ Cayley limit has the genuine original
filling tangent at its real seam. Only a separately supplied
transversality at an actually nonzero seam jet gives positive
unweighted dα area on its covered strict left. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_seam_filling_tangent_and_conditional_horizontal_area
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (hSlice : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ x : P,(x,0)∈Q.source→p+x∈V₀ ∧ Q (x,0)=(height,ι (p+x)))
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W) (N : NNReal)
    (hC : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hReal : ∀ z∈closedBall p₁ ε₁∪closedBall p₂ ε₂,z.1=0→(g z).2=0)
    (hLeft : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft,
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let V := ball p₁ ε₁∪ball p₂ ε₂
    let u := fun z=>(Q (g z)).2
    let k := fun z=>p+(g z).1
    let H := fun w=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) w domainS domainT
    ∀ z∈V,z.1=0→
      k z∈V₀ ∧ Q (g z)=(height,ι (k z)) ∧
      mfderiv IP IE u z domainT=mfderiv IP IE ι (k z) (fderiv ℝ k z domainT) ∧
      mfderiv IP IE u z domainT∈(mfderiv IP IE ι (k z)).toLinearMap.range ∧
      (fderiv ℝ g z≠0→(show E from R.atPoint (u z))∉(mfderiv IP IE ι (k z)).toLinearMap.range→
        mfderiv IP IE u z domainS≠0 ∧ 0<H z ∧
        ∀ δ>0,let A := (V∩nativeHoferCROpenLeft)∩ball z δ
          (∀ w∈A,0≤H w) ∧ (∃ w∈A,0<H w) ∧
          0<∫⁻ w in A,ENNReal.ofReal (H w) ∂volume) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let V := ball p₁ ε₁∪ball p₂ ε₂
  let u := fun w=>(Q (g w)).2
  let a := fun w=>(Q (g w)).1
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let H := fun w=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) w domainS domainT
  have hV : IsOpen V := isOpen_ball.union isOpen_ball
  have hg : ContDiffOn ℝ 1 g V := hLim.actual_union_c1
  have hG : MapsTo g V Q.source := fun _ hz=>hC (hz.elim
    (fun hy=>hLim.first.values_in_range (ball_subset_closedBall hy))
    (fun hy=>hLim.second.values_in_range (ball_subset_closedBall hy)))
  have hRealV (w : P) (hw : w∈V) (hw₀ : w.1=0) : (g w).2=0 :=
    hReal w (hw.elim (fun hy=>Or.inl (ball_subset_closedBall hy)) (fun hy=>Or.inr (ball_subset_closedBall hy))) hw₀
  obtain ⟨hQ,hBack,hB⟩ := hChart
  have hTangent := actual_native_hofer_aligned_real_seam_tangent_is_actual_filling_derivative Q hQ
    ι height p hV₀ hι hSlice g hV hg hG hRealV
  obtain ⟨hu,ha,hCR⟩ := actual_native_hofer_same_C1_limit_CR_through_real_seam α R hR J hJ₀
    anchor ι height p q ⟨hQ,hB⟩ g hV hg hG hLeft
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hgd (w : P) (hw : w∈V) : DifferentiableAt ℝ g w :=
    ((hg w hw).contDiffAt (hV.mem_nhds hw)).differentiableAt one_ne_zero
  have hJ' (x : M) (v : E) (hv : Form.eval₁ α x v=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) x v (J x v) := by
    by_cases h : v=0
    · rw [h,map_zero]
      let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α x
      change 0≤B ![0,0]
      exact (B.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)).ge
    · exact (hJ x v hv h).le
  have hSign (w : P) (hw : w∈V∩nativeHoferCROpenLeft) : 0≤H w := by
    have hw' : w∈V∩nativeHoferCRClosedLeft := ⟨hw.1,(show w.1<0 from hw.2).le⟩
    have hN := native_hofer_C1_genuine_cutoff_nonnegative_on_original_CR α hα R hR J hJ'
      u₀ a₀ Q.open_source hu₀ ha₀ g unitHoferCutoff w (hgd w hw.1) (hG hw.1) (hCR w hw')
    rw [native_hofer_C1_unit_cutoff_is_literal_native_horizontal_pair α hα u₀ a₀ Q.open_source hu₀ ha₀
      g w (hgd w hw.1) (hG hw.1)] at hN
    exact hN
  dsimp only
  intro z hz hzero
  obtain ⟨hK,hVal,hJet,hRange⟩ := hTangent z hz hzero
  refine ⟨hK,hVal,hJet,hRange,?_⟩
  intro hNZ hTrans
  let Tdisk := (mfderiv IP IE ι (p+(g z).1)).toLinearMap.range
  have hZ : z∈V∩nativeHoferCRClosedLeft := ⟨hz,hzero.le⟩
  have hUd := ((hu z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hAd := ((ha z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
  have hN := native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets Q hBack g hV hG z hz hAd hUd hNZ
  have hAt := native_hofer_fixed_actual_seam_height_tangential_derivative_zero a height hV z hz hzero hAd
    (fun w hw hw₀=>congrArg Prod.fst (hTangent w hw hw₀).2.1)
  obtain ⟨hNon,hPos⟩ := native_hofer_transverse_actual_seam_nonzero_jet_forces_horizontal_pair_pos
    α R hR (J (u z)) u a z (hCR z hZ) (hJ _) hAt hN Tdisk hRange hTrans
  have hP : 0<H z := by
    unfold H Form.eval₂ Form.pullback
    change 0<Form.exteriorDerivative α (u z) (fun i=>mfderiv IP IE u z (![domainS,domainT] i))
    have e : (fun i=>mfderiv IP IE u z (![domainS,domainT] i))=
        ![mfderiv IP IE u z domainS,mfderiv IP IE u z domainT] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hPos
  refine ⟨hNon,hP,?_⟩
  intro δ hδ
  obtain ⟨hPoint,hInt⟩ := native_hofer_C1_positive_actual_horizontal_pair_at_seam_gives_strict_left_integral
    α hα u₀ a₀ Q.open_source hu₀ ha₀ g hV hg hG z hz hzero hP δ hδ
  exact ⟨fun w hw=>hSign w hw.1,hPoint,hInt⟩

#print axioms actual_native_bishop_same_Cayley_seam_filling_tangent_and_conditional_horizontal_area
end CannasHarness.Smooth.Ch11HoferNativeBoundary
