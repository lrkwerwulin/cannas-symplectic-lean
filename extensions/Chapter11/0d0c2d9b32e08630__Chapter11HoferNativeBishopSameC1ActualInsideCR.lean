import CannasHarness.Chapter11HoferNativeBishopSameC0TangentOutward

/-! The actual normalized original Bishop disks solve the aligned
coordinate equation on their strict left. The same fixed-window
value and ordinary derivative limit preserves it and hence the
same native signed cylindrical equation; no supplied limit CR. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1660000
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
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_fixed_Cayley_C1_limit_solves_original_strict_left_CR
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJ₂ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContinuousOn B Q.source)
    (z₀ : P) (γ : ℝ) (C : Set W) (N : NNReal)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit z₀ γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball z₀ γ∩nativeHoferCROpenLeft→
        (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
          nativeHoferBishopCayleyProjection F b ρ (σ n) z)∈Q.target) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let u := fun z=>(Q (g z)).2
    let a := fun z=>(Q (g z)).1
    let U := ball z₀ γ∩nativeHoferCROpenLeft
    ContMDiffOn IP IE 1 u U ∧ ContDiffOn ℝ 1 a U ∧
      ∀ z∈U,CylindricalCRAt α X (J (u z)) u a z := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
  let U := ball z₀ γ∩nativeHoferCROpenLeft
  let h := fun n=>nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)
  let u := fun n=>nativeHoferBishopCayleyProjection F b ρ (σ n)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v (σ n))
  have hU : IsOpen U := isOpen_ball.inter native_hofer_CR_open_left_isOpen
  have hg : MapsTo g U Q.source := fun _ hz=>hCQ (hLim.values_in_range (ball_subset_closedBall hz.1))
  obtain ⟨hQ,hBC⟩ := hChart
  have hn (n : ℕ) (z : P) (hz : z∈U) : f n z=Q.symm (h n z,u n z) :=
    native_hofer_even_odd_left _ (show z.1≤0 from (show z.1<0 from hz.2).le)
  have hEach (n : ℕ) (z : P) (hz : z∈U) :
      fderiv ℝ (f n) z domainT=B (f n z) (fderiv ℝ (f n) z domainS) := by
    obtain ⟨hu,hh⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ (σ n)
    have hUL : U⊆nativeHoferCRClosedLeft :=
      fun w hw=>show w.1≤0 from (show w.1<0 from hw.2).le
    have hUD := (((hu.mono hUL) z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have hAD := (((hh.mono hUL) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hOriginal := actual_native_cayley_chart_interior_CR α X hX J hJ₂
      (F.projection (σ n)) (F.height (σ n)) (F.isOpen_neighborhood (σ n))
      (F.projection_smooth (σ n)) (F.height_smooth (σ n)) hr (hρ (σ n)) (nativeCayleyRadialDir (b (σ n)))
      (native_cayley_radial_dir_unit (b (σ n))) (F.boundaryHeight (σ n)-height)
      (F.roundClosed_subset (σ n)) (F.disk_CR (σ n)) z hz.2
    have hCR := (actual_native_hofer_smooth_aligned_chart_CR_iff α X hX J hJ₀
      anchor ι height p q (u n) (h n) z hUD hAD (hImg n z hz)).mp hOriginal
    have hE : f n=ᶠ[𝓝 z] fun w=>Q.symm (h n w,u n w) :=
      mem_of_superset (hU.mem_nhds hz) (fun w hw=>hn n w hw)
    rw [hE.fderiv_eq,hE.eq_of_nhds]
    exact hCR
  have hLeft (z : P) (hz : z∈U) :
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS) := by
    have hV : Tendsto (fun n=>f n z) atTop (𝓝 (g z)) :=
      hLim.values_uniform.tendsto_at (ball_subset_closedBall hz.1)
    have hDer : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)) :=
      hLim.interior_uniform_actual_derivative.tendsto_at hz.1
    have hB : Tendsto (fun n=>B (f n z)) atTop (𝓝 (B (g z))) :=
      ((hBC _ (hg hz)).continuousAt (Q.open_source.mem_nhds (hg hz))).tendsto.comp hV
    have hCol (v : P) : Tendsto (fun n=>fderiv ℝ (f n) z v) atTop (𝓝 (fderiv ℝ g z v)) :=
      ((ContinuousLinearMap.apply ℝ W v).continuous.tendsto _).comp hDer
    have hEval : Continuous (fun t : (W→L[ℝ]W)×W=>t.1 t.2) :=
      (isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=W)).continuous
    have hRight : Tendsto (fun n=>B (f n z) (fderiv ℝ (f n) z domainS)) atTop
        (𝓝 (B (g z) (fderiv ℝ g z domainS))) :=
      (hEval.tendsto _).comp (hB.prodMk_nhds (hCol domainS))
    have hc : nativeHoferCRSharedReflectedCoefficient B g z=B (g z) :=
      native_hofer_variable_coefficient_left _ (show z.1≤0 from (show z.1<0 from hz.2).le)
    rw [hc]
    exact tendsto_nhds_unique (hCol domainT) (hRight.congr (fun n=>(hEach n z hz).symm))
  exact actual_native_hofer_C1_left_limit_lifts_original_CR α X hX J hJ₀ anchor ι height p q
    hQ g hU inter_subset_right (hLim.c1.mono inter_subset_left) hg hLeft

#print axioms actual_native_bishop_same_fixed_Cayley_C1_limit_solves_original_strict_left_CR
end CannasHarness.Smooth.Ch11HoferNativeBoundary
