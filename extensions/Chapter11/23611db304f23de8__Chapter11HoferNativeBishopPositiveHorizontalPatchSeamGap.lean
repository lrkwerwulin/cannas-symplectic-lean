import CannasHarness.Chapter11HoferNativeBishopSameWindowHorizontalLiminf

/-! Once the actual same-window C¹ limit has a strictly positive
horizontal jet at a genuine inside point, the chosen fixed patch
supplies the original near-depth area and the real outward gap.
The positive horizontal jet is explicit; a large total jet does
not give it, and no original seam regularity is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 2000000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
local notation "L" => P→L[ℝ]W
local notation "rad" => nativeHoferEuclideanRadius
local notation "k" => nativeHoferTurn
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_C1_positive_horizontal_patch_forces_original_mass_and_seam_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0)) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source) (hBack : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (z₀ : P) (hSeam : z₀.1=0) (γ : ℝ) (K' : Set W) (N : NNReal) (hK' : K'⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ K' N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
      (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)∈Q.target)
    (x : P) (hx : x∈ball z₀ γ∩nativeHoferCROpenLeft)
    (hPos : 0<Form.eval₂ (Form.pullback (E:=P) (fun y=>(Q (g y)).2)
      (Form.exteriorDerivative α)) x domainS domainT) :
    let U := ball z₀ γ∩nativeHoferCROpenLeft
    let u₀ := fun y=>(Q y).2
    let a₀ := fun y=>(Q y).1
    ∃ (S : Set P) (δ R₀ cap ε : ℝ),MeasurableSet S ∧ S⊆U ∧
      0<(∫⁻ y in S,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff y) ∂volume) ∧
      0<δ ∧ 0<R₀ ∧ 0<cap ∧ 0<ε ∧
      (∀ y∈S,δ≤ -y.1 ∧ rad y≤R₀ ∧ rad (y-z₀)≤cap) ∧
      let β := ((δ/4)*ε)/(k*cap^2)
      let η := β/(1+(1:ℝ)^2)
      0<η ∧ ∀ᶠ n in atTop,
        let m := σ n
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        let p := T z₀
        let B := nativeHoferRoundSeamConcentrationBlock r (ρ m) (δ/4) cap p
        let H := nativeHoferBishopOriginalHorizontal F m
        let slope := nativeHoferOriginalOutwardHeightJet r (F.height m) p
        let scaled := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height m) z₀ domainS
        ε≤(∫ y in B,H y ∂volume) ∧ β/(ρ m)≤slope ∧
          β/(1+(nativeCayleyScale r (ρ m)*z₀.2)^2)≤scaled ∧ η≤scaled := by
  let U := ball z₀ γ∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let f := nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff
  have hU : IsOpen U := isOpen_ball.inter native_hofer_CR_open_left_isOpen
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hg : ContDiffOn ℝ 1 g U := hC.c1.mono inter_subset_left
  have hG : MapsTo g U Q.source := fun _ hy=>hK' (hC.values_in_range (ball_subset_closedBall hy.1))
  have hc : ContinuousOn f U := native_hofer_C1_cutoff_density_continuousOn α hα u₀ a₀ Q.open_source
    hu₀ ha₀ g hU hg hG unitHoferCutoff
  have hEqAt := native_hofer_C1_unit_cutoff_is_literal_native_horizontal_pair α hα u₀ a₀ Q.open_source
    hu₀ ha₀ g x (((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero) (hG hx)
  have hFPos : 0<f x := by
    change 0<nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff x
    rw [hEqAt]
    exact hPos
  obtain ⟨S,hS,hSU,hArea,δ,R₀,cap,hδ,hR₀,hcap,hDeep,hR,hNear⟩ :=
    native_hofer_actual_positive_left_patch_with_fixed_depth_and_euclidean_budgets hU x z₀ hx
      (show x.1<0 from hx.2) f hc hFPos
  have hLim := actual_native_bishop_fixed_same_Cayley_window_horizontal_liminf F hr hα b ρ hρ height
    Q hQ hBack z₀ γ K' N hK' σ g D hC hImg hS hSU
  obtain ⟨ε,_,hε',hεLt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hArea
  have hε : 0<ε := ENNReal.ofReal_pos.mp hε'
  have hApproach : Tendsto (fun n=>ρ (σ n)) atTop (𝓝 0) :=
    hρ₀.comp hC.strict_subsequence.tendsto_atTop
  have hScaleSmall : ∀ᶠ n in atTop,ρ (σ n)*R₀≤2*r := by
    have h := hApproach.mul_const R₀
    rw [zero_mul] at h
    exact ((tendsto_order.1 h).2 _ (by positivity : 0<2*r)).mono (fun _ hn=>hn.le)
  have hParam : Tendsto (fun n=>nativeCayleyScale r (ρ (σ n))*z₀.2) atTop (𝓝 0) := by
    simpa only [nativeCayleyScale,zero_div,zero_mul] using (hApproach.div_const (2*r)).mul_const z₀.2
  have hParamB : ∀ᶠ n in atTop,|nativeCayleyScale r (ρ (σ n))*z₀.2|≤1 := by
    have h := hParam.abs
    rw [abs_zero] at h
    exact ((tendsto_order.1 h).2 _ (by norm_num : (0:ℝ)<1)).mono (fun _ hn=>hn.le)
  have hLower := eventually_lt_of_lt_liminf (hεLt.trans_le hLim)
  let β := ((δ/4)*ε)/(k*cap^2)
  let η := β/(1+(1:ℝ)^2)
  have hδ₄ : 0<δ/4 := by positivity
  have hβ : 0<β := div_pos (mul_pos hδ₄ hε) (mul_pos native_hofer_turn_pos (sq_pos_of_pos hcap))
  have hη : 0<η := div_pos hβ (by positivity)
  refine ⟨S,δ,R₀,cap,ε,hS,hSU,hArea,hδ,hR₀,hcap,hε,fun y hy=>⟨hDeep y hy,hR y hy,hNear y hy⟩,hη,?_⟩
  filter_upwards [hLower,hScaleSmall,hParamB] with n hlow hsmall hparam
  have hMass := actual_native_bishop_Cayley_patch_mass_lower_in_original_near_depth_block
    F hr hα hX hJ b ρ hρ height (σ n) hδ hsmall hSeam hS hDeep hR hNear ε hlow.le
  have hGap := actual_native_bishop_Cayley_original_mass_gives_outward_gap_unconditional_kernel
    F hr hα hX hJ b ρ hρ height (σ n) z₀ hSeam hδ₄ hcap hε hMass
  exact ⟨hMass,hGap.1,hGap.2.1,(hGap.2.2 1 hparam).2⟩

#print axioms actual_native_bishop_same_Cayley_C1_positive_horizontal_patch_forces_original_mass_and_seam_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
