import CannasHarness.Chapter11HoferNativeCountableClosedWindowsGlue

/-! One actual original Bishop/Cayley family and common fixed
genuine target chart on the supplied windows. The honest countable
open union is the only domain asserted. True cutoff Fatou on that
same union avoids summing overlapping window energies. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBubble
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

theorem actual_native_bishop_countable_same_Cayley_C1_CR_and_covered_finite_energy
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ j,0<ρ j)
    (anchor : M) (height : ℝ) (c : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height c)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height c) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContinuousOn B Q.source)
    (p : ℕ→P) (ε : ℕ→ℝ) (C : ℕ→Set W) (N : ℕ→NNReal)
    (U₀ : ℕ→Set P) (B₀ : ℕ→ℝ)
    (hp : ∀ i,(p i).1=0)
    (hOpen : ∀ i,IsOpen (U₀ i)) (hPad : ∀ i,closedBall (p i) (ε i)⊆U₀ i)
    (hCompact : ∀ i,IsCompact (C i))
    (hC : ∀ i,C i⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (hB₀ : ∀ i,0≤B₀ i)
    (hInputs : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      (∀ i j,ContDiffOn ℝ 1 (f j) (U₀ i)) ∧
      (∀ i j,MapsTo (f j) (closedBall (p i) (ε i)) (C i)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→‖fderiv ℝ (f j) z‖≤(N i:ℝ)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
          ‖fderiv ℝ (f j) z-fderiv ℝ (f j) w‖≤B₀ i*Real.sqrt (dist z w)))
    (hImages : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := (⋃ i,ball (p i) (ε i))∩nativeHoferCROpenLeft
      ∀ j z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height j z,
        nativeHoferBishopCayleyProjection F b ρ j z)∈Q.target)
    (hCR : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      ∀ j z,z∈(⋃ i,ball (p i) (ε i))→
        fderiv ℝ (f j) z domainT=nativeHoferCRSharedReflectedCoefficient B (v j) z (fderiv ℝ (f j) z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let f := fun j=>nativeHoferEvenOddExtension (v j)
    let V := ⋃ i,ball (p i) (ε i)
    let U := V∩nativeHoferCROpenLeft
    let u₀ := fun y=>(Q y).2
    let a₀ := fun y=>(Q y).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    ∃ (σ : ℕ→ℕ) (g : P→W) (D : P→L),
      NativeHoferCRCountableActualClosedWindowLimit p ε C N f σ g D ∧
      (∀ z∈V,fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS)) ∧
      (∀ z∈V∩nativeHoferCRClosedLeft,CylindricalCRAt α R (J ((u₀∘g) z)) (u₀∘g) (a₀∘g) z) ∧
      (∀ z∈U,∀ d : AdmissibleHoferCutoff,0≤nativeHoferC1TargetPullbackDensity α u₀ a₀ g d z) ∧
      cap<(∞:ℝ≥0∞) ∧ ∀ A : Set P,MeasurableSet A→A⊆U→
        let e n := actualOpenDomainHoferEnergy α (nativeHoferBishopCayleyProjection F b ρ (σ n))
          (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) A
        nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A≤liminf e atTop ∧ liminf e atTop≤cap := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun j=>nativeHoferEvenOddExtension (v j)
  let V := ⋃ i,ball (p i) (ε i)
  let U := V∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
  have hV : IsOpen V := isOpen_iUnion (fun _=>isOpen_ball)
  have hU : IsOpen U := hV.inter native_hofer_CR_open_left_isOpen
  obtain ⟨hQ,hB⟩ := hChart
  obtain ⟨hf,hRange,hGrad,hMod⟩ := hInputs
  obtain ⟨σ,hσ,hPer⟩ := native_hofer_actual_countable_one_subsequence_of_uniform_closed_window_inputs
    f p ε C N U₀ B₀ hOpen hPad hf hCompact hRange hGrad hB₀ hMod
  obtain ⟨g,D,h⟩ := actual_native_hofer_glue_every_closed_window_of_one_actual_subsequence f p ε C N σ hσ hPer
  have hCRlim := h.original_fixed_coefficient_CR_on_union hp hRange B Q.open_source hC hB hCR
  have hG : MapsTo g V Q.source := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hC i ((h.every_window i).values_in_range (ball_subset_closedBall hi))
  obtain ⟨_,_,hCRnative⟩ := actual_native_hofer_same_C1_limit_CR_through_real_seam α R hR J hJ₀
    anchor ι height c q ⟨hQ,hB⟩ g hV h.actual_c1 hG (fun z hz=>hCRlim z hz.1)
  have hu₀ : ContMDiffOn IW IE ∞ u₀ Q.source := contMDiff_snd.comp_contMDiffOn hQ
  have ha₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hSign (z : P) (hz : z∈U) (d : AdmissibleHoferCutoff) :
      0≤nativeHoferC1TargetPullbackDensity α u₀ a₀ g d z :=
    native_hofer_C1_genuine_cutoff_nonnegative_on_original_CR α hα R hR J hJP
      u₀ a₀ Q.open_source hu₀ ha₀ g d z
      (((h.actual_c1 z hz.1).contDiffAt (hV.mem_nhds hz.1)).differentiableAt one_ne_zero) (hG hz.1)
      (hCRnative z ⟨hz.1,(show z.1<0 from hz.2).le⟩)
  obtain ⟨hFin,hFam⟩ := actual_native_bishop_Cayley_fixed_height_trace_CR_energy F hr b ρ height hρ
    hα hR hJ₂ hJP hV₀ hι hK hKV
  refine ⟨σ,g,D,h,hCRlim,hCRnative,hSign,hFin,?_⟩
  intro A hA hAU
  let fs := fun n=>f (σ n)
  let a := fun n=>nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)
  let u := fun n=>nativeHoferBishopCayleyProjection F b ρ (σ n)
  have hF₀ (j : ℕ) : ContDiffOn ℝ 1 (f j) V :=
    (contDiffOn_iUnion_iff_of_isOpen (fun _=>isOpen_ball)).mpr
      (fun i=>(hf i j).mono (ball_subset_closedBall.trans (hPad i)))
  have hF (n : ℕ) : ContDiffOn ℝ 1 (fs n) U := (hF₀ (σ n)).mono inter_subset_left
  have hFIm (n : ℕ) : MapsTo (fs n) U Q.source := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    exact hC i (hRange i (σ n) (ball_subset_closedBall hi))
  have hLift (n : ℕ) (z : P) (hz : z∈U) : Q (fs n z)=(a n z,u n z) := by
    rw [show fs n z=v (σ n) z from native_hofer_even_odd_left _ (show z.1<0 from hz.2).le]
    exact Q.right_inv (hImages (σ n) z hz)
  have hZ (z : P) (hz : z∈U) : Tendsto (fun n=>fs n z) atTop (𝓝 (g z)) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    exact (h.every_window i).values_uniform.tendsto_at (ball_subset_closedBall hi)
  have hD (z : P) (hz : z∈U) : Tendsto (fun n=>fderiv ℝ (fs n) z) atTop (𝓝 (fderiv ℝ g z)) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    rw [(h.true_derivative z hz.1).fderiv]
    exact (h.every_window i).derivatives_uniform.tendsto_at (ball_subset_closedBall hi)
  have hEnergyEq (n : ℕ) :
      nativeHoferC1TargetPullbackEnergy α u₀ a₀ (fs n) A=actualOpenDomainHoferEnergy α (u n) (a n) A := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ (σ n)
    have hs : U⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz.2).le
    exact native_hofer_C1_cutoff_energy_eq_original_smooth_on_window α hα u₀ a₀ Q.open_source hu₀ ha₀
      (fs n) (u n) (a n) hU (hF n) (hFIm n) (hu.mono hs) (ha.mono hs)
      (fun z hz=>congrArg Prod.snd (hLift n z hz))
      (fun z hz=>congrArg Prod.fst (hLift n z hz)) hA hAU
  have hLower := actual_native_hofer_C1_fixed_domain_energy_liminf α hα u₀ a₀ Q.open_source hu₀ ha₀ fs g
    hU hA hAU hF hFIm (hG.mono_left inter_subset_left) hZ hD
  have ee : (fun n=>nativeHoferC1TargetPullbackEnergy α u₀ a₀ (fs n) A)=
      fun n=>actualOpenDomainHoferEnergy α (u n) (a n) A := funext hEnergyEq
  rw [ee] at hLower
  have hA' : A⊆{z : P|z.1<0} := fun z hz=>(hAU hz).2
  refine ⟨hLower,?_⟩
  exact (liminf_le_liminf (Eventually.of_forall (fun n=>(hFam (σ n)).2.2.2 A hA'))).trans_eq
    (liminf_const cap : liminf (fun _ : ℕ=>cap) atTop=cap)

#print axioms actual_native_bishop_countable_same_Cayley_C1_CR_and_covered_finite_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
