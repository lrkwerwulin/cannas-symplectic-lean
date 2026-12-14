import CannasHarness.Chapter11HoferNativeC1PositiveHorizontalPatch

/-! Fixed constant-one Fatou on the actual original reflected
Cayley subsequence in one unchanged real target chart. The
underlying maps on the open left are precisely the old Bishop
maps, not a new approximating sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 1750000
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
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_fixed_same_Cayley_window_horizontal_liminf
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source) (hBack : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (z₀ : P) (γ : ℝ) (K' : Set W) (N : NNReal) (hK' : K'⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ K' N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
      (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)∈Q.target)
    {S : Set P} (hS : MeasurableSet S) (hSU : S⊆ball z₀ γ∩nativeHoferCROpenLeft) :
    let u₀ := fun y=>(Q y).2
    let a₀ := fun y=>(Q y).1
    (∫⁻ z in S,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff z) ∂volume)≤
      liminf (fun n=>∫⁻ z in S,
        ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height (σ n) z) ∂volume) atTop := by
  let U := ball z₀ γ∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let u := fun n=>nativeHoferBishopCayleyProjection F b ρ (σ n)
  let a := fun n=>nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v (σ n))
  have hU : IsOpen U := isOpen_ball.inter native_hofer_CR_open_left_isOpen
  have hLeft (n : ℕ) : EqOn (f n) (fun z=>Q.symm (a n z,u n z)) U := by
    intro z hz
    exact native_hofer_even_odd_left _ (show z∈nativeHoferCRClosedLeft from (show z.1<0 from hz.2).le)
  have hNative (n : ℕ) : ContMDiffOn IP IE ∞ (u n) U ∧ ContDiffOn ℝ ∞ (a n) U := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ (σ n)
    have hs : U⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz.2).le
    exact ⟨hu.mono hs,ha.mono hs⟩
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
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hG : MapsTo g U Q.source := fun _ hz=>hK' (hC.values_in_range (ball_subset_closedBall hz.1))
  have hZ (z : P) (hz : z∈U) : Tendsto (fun n=>f n z) atTop (𝓝 (g z)) :=
    hC.values_uniform.tendsto_at (ball_subset_closedBall hz.1)
  have hD (z : P) (hz : z∈U) : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)) := by
    rw [(hC.has_derivative z hz.1).fderiv]
    exact hC.derivatives_uniform.tendsto_at (ball_subset_closedBall hz.1)
  have hEq (n : ℕ) (z : P) (hz : z∈U) :
      nativeHoferC1TargetPullbackDensity α u₀ a₀ (f n) unitHoferCutoff z=
        nativeHoferBishopSameCayleyUnitDensity F b ρ height (σ n) z := by
    have hN : ∀ᶠ y in 𝓝 z,y∈U := hU.mem_nhds hz
    have hu' : u₀∘f n=ᶠ[𝓝 z] u n := hN.mono (fun y hy=>congrArg Prod.snd (hNativeLift n y hy))
    have ha' : a₀∘f n=ᶠ[𝓝 z] a n := hN.mono (fun y hy=>congrArg Prod.fst (hNativeLift n y hy))
    have he := native_hofer_C1_target_pullback_is_original_jet α hα u₀ a₀ Q.open_source hu₀ ha₀ (f n)
      unitHoferCutoff z (((hF n z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) (hFIm n hz)
    have hOrig := native_bubble_cutoff_jet_is_actual α hα (u n) (a n) hU (hNative n).1 (hNative n).2
      unitHoferCutoff z hz
    refine he.trans (?_ : nativeBubbleCutoffJet α (u₀∘f n) (a₀∘f n) unitHoferCutoff z=
      actualHoferDensity α (u n) (a n) unitHoferCutoff.toFun z)
    rw [hOrig]
    unfold nativeBubbleCutoffJet
    rw [hu'.eq_of_nhds,ha'.eq_of_nhds,hu'.mfderiv_eq (I:=IP) (I':=IE),ha'.fderiv_eq (𝕜:=ℝ)]
  have hL := actual_native_hofer_C1_fixed_horizontal_patch_liminf α hα u₀ a₀ Q.open_source hu₀ ha₀
    f g hU hS hSU hF hFIm hG hZ hD
  have hEqIntegral (n : ℕ) :
      (∫⁻ z in S,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ (f n) unitHoferCutoff z) ∂volume)=
        ∫⁻ z in S,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height (σ n) z) ∂volume :=
    setLIntegral_congr_fun hS (fun z hz=>congrArg ENNReal.ofReal (hEq n z (hSU hz)))
  exact hL.trans (liminf_le_liminf (Eventually.of_forall (fun n=>(hEqIntegral n).le)))

#print axioms actual_native_bishop_fixed_same_Cayley_window_horizontal_liminf
end CannasHarness.Smooth.Ch11HoferNativeBoundary
