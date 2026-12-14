import CannasHarness.Chapter11HoferNativeNonzeroInteriorJetHeightOrHorizontal
import CannasHarness.Chapter11HoferNativeBishopSameC1ActualInsideCR

/-! On the same actual C¹ reflected window, retain one genuine
nonzero strict-left jet. Positive horizontal area is used at that
point; the zero-horizontal alternative uses the ordinary interior
height maximum to make the deficit strictly positive there. The
two routes need not choose the same physical rescaled seam point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 2240000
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
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_nonzero_strict_left_jet_forces_some_seam_outward_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJ₂ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJ : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (z₀ : P) (hz₀ : z₀.1=0) (γ : ℝ) (C : Set W) (N : NNReal)
    (hC : IsCompact C) (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (x : P) (hx : x∈ball z₀ γ∩nativeHoferCROpenLeft) (hNZ : fderiv ℝ g x≠0) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun z=>(Q (g z)).1
    let u := fun z=>(Q (g z)).2
    let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x domainS domainT
    ∃ z∈ball z₀ γ,z.1=0 ∧
      (∃ η>0,∀ᶠ n in atTop,
        let m := σ n
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height m) z domainS ∧
        η/(ρ m)≤nativeHoferOriginalOutwardHeightJet r (F.height m) (T z)) ∧
      ((z=z₀ ∧ 0<H ∧ ∃ (δ cap ε : ℝ),0<δ ∧ 0<cap ∧ 0<ε ∧ ∀ᶠ n in atTop,
        let m := σ n
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        let W₀ := nativeHoferRoundSeamConcentrationBlock r (ρ m) (δ/4) cap (T z)
        ε≤(∫ y in W₀,nativeHoferBishopOriginalHorizontal F m y ∂volume)) ∨
      (z=(0,x.2) ∧ H=0 ∧ fderiv ℝ a x≠0 ∧ 0<height-a x ∧
        ∃ ℓ>0,ℓ< -x.1 ∧ ∃ m>0,nativeHoferTrueInnerRing z (-x.1) ℓ⊆ball z₀ γ∩nativeHoferCROpenLeft ∧
          ∀ᶠ n in atTop,∀ y∈nativeHoferTrueInnerRing z (-x.1) ℓ,
            m≤nativeHoferBishopCayleyHeightDeficit F b ρ height (σ n) y)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let a := fun z=>(Q (g z)).1
  let u := fun z=>(Q (g z)).2
  let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x domainS domainT
  let V := ball z₀ γ
  let U := V∩nativeHoferCROpenLeft
  let w := fun n=>nativeHoferBishopCayleyHeightDeficit F b ρ height (σ n)
  let f := fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (σ n))
  have hU : IsOpen U := isOpen_ball.inter native_hofer_CR_open_left_isOpen
  have hGC : MapsTo g U C := fun _ hy=>hLim.values_in_range (ball_subset_closedBall hy.1)
  have hG : MapsTo g U Q.source := fun _ hy=>hCQ (hGC hy)
  have hC₀ : TendstoUniformlyOn f g atTop U := hLim.values_uniform.mono
    (fun _ hy=>ball_subset_closedBall hy.1)
  obtain ⟨hQ,hBack,hB⟩ := hChart
  have hJ' (p' : M) (v : E) (hv : Form.eval₁ α p' v=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) p' v (J p' v) := by
    by_cases hn : v=0
    · rw [hn,map_zero]
      let β : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p'
      change 0≤β ![0,0]
      exact (β.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)).ge
    · exact (hJ p' v hv hn).le
  have hW : TendstoUniformlyOn w (fun y=>height-a y) atTop U :=
    actual_native_bishop_same_Cayley_chart_C0_deficit_converges F b ρ height Q C hC hCQ σ g
      inter_subset_right hGC hC₀ hCore
  have hTop : ∀ᶠ y in 𝓝 x,a y≤height := by
    refine mem_of_superset (hU.mem_nhds hx) ?_
    intro y hy
    have hp : 0≤height-a y := ge_of_tendsto' (hW.tendsto_at hy) (fun n=>
      (actual_native_bishop_Cayley_height_deficit_geometry F hr hα hX hJ₂ hJ'
        b ρ hρ height (σ n)).2.1 y (show y.1≤0 from (show y.1<0 from hy.2).le))
    exact sub_nonneg.mp hp
  obtain ⟨hu,ha,hCR⟩ := actual_native_bishop_same_fixed_Cayley_C1_limit_solves_original_strict_left_CR
    F hr hX hJ₀ hJ₂ b ρ hρ height anchor p q ⟨hQ,hB⟩ z₀ γ C N hCQ σ g D hLim
    (fun n y hy=>(hCore n y hy).1)
  have hUD := ((hu x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hAD := ((ha x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hFull := native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets Q hBack g hU hG x hx hAD hUD hNZ
  have hCases : 0<H ∨ (H=0 ∧ fderiv ℝ a x≠0 ∧ 0<height-a x) :=
    native_hofer_true_CR_nonzero_interior_jet_positive_horizontal_or_height_deficit
      α X hX (J (u x)) u a height x (hCR x hx) (hJ _) hTop hFull
  have hScale (z : P) (hz : z.1=0) (η : ℝ) (hη : 0<η) (n : ℕ)
      (h : η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z domainS) :
      η/(ρ (σ n))≤nativeHoferOriginalOutwardHeightJet r (F.height (σ n))
        (nativeCayleyDiskChart r (ρ (σ n)) (nativeCayleyRadialDir (b (σ n))) z) := by
    have hs := ((actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
      F hr b ρ hρ height (σ n) z hz).2 η).mp h
    have hMul : η≤η*(1+(nativeCayleyScale r (ρ (σ n))*z.2)^2) :=
      calc
        η=η*(1:ℝ) := (mul_one _).symm
        _≤_ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg (nativeCayleyScale r (ρ (σ n))*z.2))) hη.le
    exact (div_le_div_of_nonneg_right hMul (hρ _).le).trans hs
  dsimp only
  rcases hCases with hPos | ⟨hH₀,hA,hGap⟩
  · obtain ⟨_,δ,_,cap,ε,_,_,_,hδ,_,hcap,hε,_,hη,hEv⟩ :=
      actual_native_bishop_same_Cayley_C1_positive_horizontal_patch_forces_original_mass_and_seam_gap
        F hr hα hX hJ' b ρ hρ hρ₀ height Q hQ hBack z₀ hz₀ γ C N hCQ σ g D hLim
        (fun n y hy=>(hCore n y hy).1) x hx hPos
    let η := ((δ/4)*ε)/(nativeHoferTurn*cap^2)/(1+(1:ℝ)^2)
    have hγ : 0<γ := dist_nonneg.trans_lt hx.1
    refine ⟨z₀,mem_ball_self hγ,hz₀,⟨η,hη,?_⟩,Or.inl ⟨rfl,hPos,δ,cap,ε,hδ,hcap,hε,?_⟩⟩
    · exact hEv.mono (fun n h=>⟨h.2.2.2,hScale z₀ hz₀ η hη n h.2.2.2⟩)
    · exact hEv.mono (fun _ h=>h.1)
  · let z : P := (0,x.2)
    let R := -x.1
    obtain ⟨hz,hR,hCenter⟩ := native_hofer_actual_left_point_tangent_center_at_same_ball z₀ x hz₀ γ hx
    have hCenter' : nativeHoferTangentDiskCenter z R=x := hCenter
    have hCenterV : nativeHoferTangentDiskCenter z R∈V := hCenter'.symm ▸ hx.1
    have hPos : 0<height-(Q (g (nativeHoferTangentDiskCenter z R))).1 := by
      rw [hCenter']
      exact hGap
    obtain ⟨ℓ,hℓ,hℓR,m,hm,hRing,hη,hEv⟩ :=
      actual_native_bishop_same_Cayley_C0_positive_tangent_center_forces_original_normal_gap F hr
        hα hX hJ₂ hJ' b ρ hρ height Q C hC hCQ σ g isOpen_ball hLim.c1.continuousOn hGC
        hC₀ hCore z rfl R hR hCenterV hPos
    refine ⟨z,hz,rfl,⟨2*(m/nativeHoferRoundLogWidth R ℓ)/R,hη,hEv.mono (fun _ h=>h.2)⟩,
      Or.inr ⟨rfl,hH₀,hA,hGap,ℓ,hℓ,hℓR,m,hm,hRing,?_⟩⟩
    exact hEv.mono (fun _ h=>h.1)

#print axioms actual_native_bishop_same_Cayley_nonzero_strict_left_jet_forces_some_seam_outward_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
