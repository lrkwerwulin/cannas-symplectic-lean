import CannasHarness.Chapter11HoferNativeSignedSeamJetDichotomy
import CannasHarness.Chapter11HoferNativeBishopSameSeamActualSlopeConvergence

/-! The native dichotomy at a truly fixed same-window seam. In the
horizontal case positivity enters the genuine open-left window and
the previous positive-mass bridge gives a quantitative slope. In the
pure Reeb case the sign of the actual disk slopes passes to the same
limit and rules out a negative longitudinal jet. No inference from
the independently normalized moving interior point to this seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 35000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory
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

theorem actual_native_bishop_same_Cayley_nonzero_fixed_seam_jet_forces_signed_outward_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJ : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (z₀ : P) (hz₀ : z₀.1=0) (γ : ℝ) (hγ : 0<γ) (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (hLeft : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ∀ z∈ball z₀ γ∩nativeHoferCROpenLeft,
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS))
    (hFull : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ¬(fderiv ℝ (fun z=>(Q (g z)).1) z₀=0 ∧ mfderiv IP IE (fun z=>(Q (g z)).2) z₀=0)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun z=>(Q (g z)).1
    let u := fun z=>(Q (g z)).2
    let aS := fderiv ℝ a z₀ domainS
    let H := fun z=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) z domainS domainT
    let U := mfderiv IP IE u z₀
    0<aS ∧
    (∃ η>0,∀ᶠ n in atTop,
      let m := σ n
      let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
      η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height m) z₀ domainS ∧
        η/(ρ m)≤nativeHoferOriginalOutwardHeightJet r (F.height m) (T z₀)) ∧
    ((U domainS≠0 ∧ 0<H z₀ ∧ (∃ x∈ball z₀ γ∩nativeHoferCROpenLeft,0<H x) ∧
        ∃ (δ cap ε : ℝ),0<δ ∧ 0<cap ∧ 0<ε ∧ ∀ᶠ n in atTop,
          let m := σ n
          let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
          let B := nativeHoferRoundSeamConcentrationBlock r (ρ m) (δ/4) cap (T z₀)
          ε≤(∫ y in B,nativeHoferBishopOriginalHorizontal F m y ∂volume)) ∨
      (U domainS=0 ∧ H z₀=0 ∧ U domainT=aS • (show E from X.atPoint (u z₀)))) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let a := fun z=>(Q (g z)).1
  let u := fun z=>(Q (g z)).2
  let aS := fderiv ℝ a z₀ domainS
  let H := fun z=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) z domainS domainT
  let V := ball z₀ γ
  let u₀ := fun w : W=>(Q w).2
  let a₀ := fun w : W=>(Q w).1
  let U : P→L[ℝ]E := mfderiv IP IE u z₀
  let A := fun n=>fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z₀ domainS
  have hZ : z₀∈V := mem_ball_self hγ
  have hV : IsOpen V := isOpen_ball
  have hG : MapsTo g V Q.source := fun _ hz=>hCQ (hLim.values_in_range (ball_subset_closedBall hz))
  obtain ⟨hQ,hBack,hB⟩ := hChart
  have hJ' (x : M) (w : E) (hw : Form.eval₁ α x w=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) x w (J x w) := by
    by_cases h : w=0
    · rw [h,map_zero]
      let β : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α x
      change 0≤β ![0,0]
      exact (β.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)).ge
    · exact (hJ x w hw h).le
  have hNZ := native_hofer_actual_nonzero_original_pair_jet_implies_nonzero_chart_jet Q hQ g z₀ (hG hZ)
    (hLim.has_derivative z₀ hZ).differentiableAt hFull
  have hHeights := actual_native_bishop_same_Cayley_seam_height_and_nonzero_jet_slope_limit F hr
    b ρ hρ height Q hQ z₀ γ C N hC hCQ σ g D hLim hCore
  have hSlope : Tendsto A atTop (𝓝 aS) := (hHeights z₀ hZ hz₀).2 hNZ
  have hOut : 0≤aS := ge_of_tendsto' hSlope (fun n=>
    actual_native_bishop_Cayley_original_seam_scaled_height_nonnegative
      F hr hα hX hJ' b ρ hρ height (σ n) z₀ hz₀)
  obtain ⟨_,ha,hCR⟩ := actual_native_hofer_same_C1_limit_CR_through_real_seam α X hX J hJ₀
    anchor ι height p q ⟨hQ,hB⟩ g hV hLim.c1 hG hLeft
  have haD : DifferentiableAt ℝ a z₀ :=
    ((ha z₀ hZ).contDiffAt (hV.mem_nhds hZ)).differentiableAt one_ne_zero
  have ht := native_hofer_fixed_actual_seam_height_tangential_derivative_zero a height hV z₀ hZ hz₀ haD
    (fun w hw hw₀=>(hHeights w hw hw₀).1)
  have hD := native_hofer_nonzero_full_seam_jet_horizontal_or_positive_signed_height
    α X hX (J (u z₀)) u a z₀ (hCR z₀ ⟨hZ,hz₀.le⟩) (hJ _) ht hOut hFull
  have hHEq : H z₀=Form.eval₂ (Form.exteriorDerivative α) (u z₀) (U domainS) (U domainT) := by
    unfold H Form.eval₂ Form.pullback
    change Form.exteriorDerivative α (u z₀) (fun i=>U (![domainS,domainT] i))=
      Form.exteriorDerivative α (u z₀) ![U domainS,U domainT]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hScale (η : ℝ) (hη : 0<η) (n : ℕ) (h : η≤A n) :
      η/(ρ (σ n))≤nativeHoferOriginalOutwardHeightJet r (F.height (σ n))
        (nativeCayleyDiskChart r (ρ (σ n)) (nativeCayleyRadialDir (b (σ n))) z₀) := by
    have hs := ((actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
      F hr b ρ hρ height (σ n) z₀ hz₀).2 η).mp h
    have hMul : η≤η*(1+(nativeCayleyScale r (ρ (σ n))*z₀.2)^2) :=
      calc
        η = η*(1:ℝ) := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg (nativeCayleyScale r (ρ (σ n))*z₀.2))) hη.le
    exact (div_le_div_of_nonneg_right hMul (hρ _).le).trans hs
  dsimp only at hD ⊢
  rcases hD with ⟨hS,hHP⟩ | ⟨hS,hHz,hP,hPure⟩
  · have hP : 0<H z₀ := hHEq.symm ▸ hHP
    have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
    have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
    obtain ⟨⟨x,hx,hxP⟩,_⟩ := native_hofer_C1_positive_actual_horizontal_pair_at_seam_gives_strict_left_integral
      α hα u₀ a₀ Q.open_source hu₀ ha₀ g hV hLim.c1 hG z₀ hZ hz₀ hP γ hγ
    obtain ⟨_,δ,_,cap,ε,_,_,_,hδ,_,hcap,hε,_,hη,hEv⟩ :=
      actual_native_bishop_same_Cayley_C1_positive_horizontal_patch_forces_original_mass_and_seam_gap
        F hr hα hX hJ' b ρ hρ hρ₀ height Q hQ hBack z₀ hz₀ γ C N hCQ σ g D hLim
        (fun n z hz=>(hCore n z hz).1) x hx.1 hxP
    let η := ((δ/4)*ε)/(nativeHoferTurn*cap^2)/(1+(1:ℝ)^2)
    have hEvA : ∀ᶠ n in atTop,η≤A n := hEv.mono (fun _ h=>h.2.2.2)
    have hA : η≤aS := ge_of_tendsto hSlope hEvA
    refine ⟨hη.trans_le hA,⟨η,hη,hEvA.mono (fun n h=>⟨h,hScale η hη n h⟩)⟩,
      Or.inl ⟨hS,hP,⟨x,hx.1,hxP⟩,δ,cap,ε,hδ,hcap,hε,?_⟩⟩
    exact hEv.mono (fun _ h=>h.1)
  · let η := aS/2
    have hη : 0<η := half_pos hP
    have hL : η<aS := half_lt_self hP
    have hEv : ∀ᶠ n in atTop,η≤A n :=
      ((tendsto_order.1 hSlope).1 η hL).mono (fun _ hn=>hn.le)
    exact ⟨hP,⟨η,hη,hEv.mono (fun n h=>⟨h,hScale η hη n h⟩)⟩,
      Or.inr ⟨hS,hHEq.trans hHz,hPure⟩⟩

#print axioms actual_native_bishop_same_Cayley_nonzero_fixed_seam_jet_forces_signed_outward_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
