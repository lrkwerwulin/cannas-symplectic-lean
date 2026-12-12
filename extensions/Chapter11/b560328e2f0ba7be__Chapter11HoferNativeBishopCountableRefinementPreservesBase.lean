import CannasHarness.Chapter11HoferNativeBaseCutoffValueJetUniqueness

/-! Refine the already selected actual Bishop family, not a second
family. Original base values, jets, actual moving center, seam
trace and exact cutoff integrals survive on the covered base. -/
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
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_countable_refinement_preserves_original_base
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
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C₀ : Set W) (N₀ : NNReal)
    (hComp₀ : IsCompact C₀)
    (hC₀ : C₀⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (μ : ℕ→ℕ) (g₀ : P→W) (D₀ : P→L)
    (hBase : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C₀ N₀ (fun j=>nativeHoferEvenOddExtension (v j)) μ g₀ D₀)
    (hBaseCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈(ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (μ n) z,
        nativeHoferBishopCayleyProjection F b ρ (μ n) z)
      y∈Q.target ∧ Q.symm y∈C₀)
    (p : ℕ→P) (ε : ℕ→ℝ) (C : ℕ→Set W) (N : ℕ→NNReal)
    (U₀ : ℕ→Set P) (B₀ : ℕ→ℝ)
    (hp : ∀ i,(p i).1=0)
    (hOpen : ∀ i,IsOpen (U₀ i)) (hPad : ∀ i,closedBall (p i) (ε i)⊆U₀ i)
    (hCompact : ∀ i,IsCompact (C i))
    (hC : ∀ i,C i⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (hB₀ : ∀ i,0≤B₀ i)
    (hInputs : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v := fun j=>nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (μ j)
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      (∀ i j,ContDiffOn ℝ 1 (f j) (U₀ i)) ∧
      (∀ i j,MapsTo (f j) (closedBall (p i) (ε i)) (C i)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→‖fderiv ℝ (f j) z‖≤(N i:ℝ)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
          ‖fderiv ℝ (f j) z-fderiv ℝ (f j) w‖≤B₀ i*Real.sqrt (dist z w)))
    (hImages : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := (⋃ i,ball (p i) (ε i))∩nativeHoferCROpenLeft
      ∀ j z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height (μ j) z,
        nativeHoferBishopCayleyProjection F b ρ (μ j) z)∈Q.target)
    (hCR : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      let v := fun j=>nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (μ j)
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      ∀ j z,z∈(⋃ i,ball (p i) (ε i))→
        fderiv ℝ (f j) z domainT=nativeHoferCRSharedReflectedCoefficient B (v j) z (fderiv ℝ (f j) z domainS))
    (hInclude : ball p₁ ε₁∪ball p₂ ε₂⊆⋃ i,ball (p i) (ε i))
    (hInside : ∀ j,b j∈nativeHoferRoundDisk r) (x : P)
    (hx : x∈ball p₁ ε₁∪ball p₂ ε₂)
    (hZ : Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (ρ (μ n)) (b (μ n))) atTop (𝓝 x))
    (hLower : (1/8:ℝ)≤‖fderiv ℝ g₀ x‖) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let f := fun j=>nativeHoferEvenOddExtension (v j)
    let Vb := ball p₁ ε₁∪ball p₂ ε₂
    let V := ⋃ i,ball (p i) (ε i)
    let Ub := Vb∩nativeHoferCROpenLeft
    let U := V∩nativeHoferCROpenLeft
    let u₀ := fun y=>(Q y).2
    let a₀ := fun y=>(Q y).1
    let z := fun j=>nativeCayleyOriginalCenterPoint r (ρ j) (b j)
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    ∃ (τ : ℕ→ℕ) (g : P→W) (D : P→L),
      let σ := μ∘τ
      NativeHoferCRCountableActualClosedWindowLimit p ε C N (f∘μ) τ g D ∧
      StrictMono σ ∧ EqOn g g₀ Vb ∧ EqOn (fderiv ℝ g) (fderiv ℝ g₀) Vb ∧
      Tendsto (fun n=>z (σ n)) atTop (𝓝 x) ∧
      (∃ i,x∈ball (p i) (ε i) ∧ ∀ᶠ n in atTop,z (σ n)∈Vb∩ball (p i) (ε i)) ∧
      (∀ n,(z (σ n)).1<0 ∧
        nativeCayleyDiskChart r (ρ (σ n)) (nativeCayleyRadialDir (b (σ n))) (z (σ n))=b (σ n)) ∧
      Tendsto (fun n=>f (σ n) (z (σ n))) atTop (𝓝 (g x)) ∧
      Tendsto (fun n=>fderiv ℝ (f (σ n)) (z (σ n))) atTop (𝓝 (fderiv ℝ g x)) ∧
      (1/8:ℝ)≤‖fderiv ℝ g x‖ ∧
      (∀ δ>0,∃ y∈Ub∩ball x δ,Q (g y)≠Q (g x)) ∧
      (∀ w∈Vb,w.1=0→a₀ (g w)=height ∧ u₀ (g w)∈ι '' K ∧
        CylindricalCRAt α R (J (u₀ (g w))) (u₀∘g) (a₀∘g) w) ∧
      (∀ A : Set P,MeasurableSet A→A⊆Ub→
        (∀ d : AdmissibleHoferCutoff,
          (∫⁻ w in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g d w) ∂volume)=
          ∫⁻ w in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g₀ d w) ∂volume) ∧
        nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A=nativeHoferC1TargetPullbackEnergy α u₀ a₀ g₀ A) ∧
      cap<(∞:ℝ≥0∞) ∧ ∀ A : Set P,MeasurableSet A→A⊆U→
        let e n := actualOpenDomainHoferEnergy α (nativeHoferBishopCayleyProjection F b ρ (σ n))
          (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) A
        nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A≤liminf e atTop ∧ liminf e atTop≤cap := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun j=>nativeHoferEvenOddExtension (v j)
  let Vb := ball p₁ ε₁∪ball p₂ ε₂
  let V := ⋃ i,ball (p i) (ε i)
  let Ub := Vb∩nativeHoferCROpenLeft
  let u₀ := fun y=>(Q y).2
  let a₀ := fun y=>(Q y).1
  let z := fun j=>nativeCayleyOriginalCenterPoint r (ρ j) (b j)
  have hVb : IsOpen Vb := isOpen_ball.union isOpen_ball
  let Fμ := F.reindex μ
  let bμ := b∘μ
  let ρμ := ρ∘μ
  obtain ⟨τ,g,D,hCw,_,hNative,_,hFin,hEnergy⟩ :=
    actual_native_bishop_countable_same_Cayley_C1_CR_and_covered_finite_energy
      Fμ hr hα hR hJ₀ hJ₂ hJP hV₀ hι hK hKV bμ ρμ (fun j=>hρ (μ j))
      anchor height c q hChart p ε C N U₀ B₀ hp hOpen hPad hCompact hC hB₀ hInputs hImages hCR
  have hCount : NativeHoferCRCountableActualClosedWindowLimit p ε C N (f∘μ) τ g D := hCw
  let σ := μ∘τ
  obtain ⟨hG,hD⟩ := native_hofer_countable_refinement_retains_original_base_values_and_jets hBase hCount
  have hGb : EqOn g g₀ Vb := fun _ hw=>hG ⟨hw,hInclude hw⟩
  have hDb : EqOn (fderiv ℝ g) (fderiv ℝ g₀) Vb := fun _ hw=>hD ⟨hw,hInclude hw⟩
  obtain ⟨hσ,hZ',hWin,hValue,hJet,hLower'⟩ := native_hofer_countable_refinement_keeps_original_moving_center_and_true_bound
    hBase hCount z x ⟨hx,hInclude hx⟩ hZ (1/8) hLower
  have hCayley (j : ℕ) : (z j).1<0 ∧
      nativeCayleyDiskChart r (ρ j) (nativeCayleyRadialDir (b j)) (z j)=b j := by
    have hInv := actual_native_Cayley_original_center_inverse hr (hρ j) (b j) (hInside j)
    exact ⟨hInv.1,hInv.2.2.1⟩
  have hxL : x∈nativeHoferCRClosedLeft :=
    (isClosed_le (continuous_fst : Continuous (fun w : P=>w.1)) continuous_const).mem_of_tendsto hZ
      (Eventually.of_forall (fun n=>(hCayley (μ n)).1.le))
  have hMap : MapsTo g V Q.source := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact hC i ((hCount.every_window i).values_in_range (ball_subset_closedBall hi))
  have hNon (δ : ℝ) (hδ : 0<δ) : ∃ y∈Ub∩ball x δ,Q (g y)≠Q (g x) := by
    have hNe : fderiv ℝ g x≠0 := by
      intro he
      rw [he,norm_zero] at hLower'
      norm_num at hLower'
    obtain ⟨y,hy,hn⟩ := actual_native_nonconstant_on_original_open_left_of_true_derivative hVb
      g x hx hxL (hCount.actual_c1.continuousOn.mono hInclude)
      (hCount.true_derivative x (hInclude hx)).differentiableAt hNe δ hδ
    exact ⟨y,⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩,
      fun he=>hn (Q.injOn (hMap (hInclude hy.1.1)) (hMap (hInclude hx)) he)⟩
  obtain ⟨_,_,hTrace⟩ := actual_native_bishop_same_Cayley_C1_limit_has_native_seam_trace
    F hr b ρ height hρ Q hι hK hKV p₁ p₂ ε₁ ε₂ C₀ N₀ hComp₀ hC₀ μ g₀ D₀ hBase hBaseCore
  have hSeam (w : P) (hw : w∈Vb) (hzero : w.1=0) :
      a₀ (g w)=height ∧ u₀ (g w)∈ι '' K ∧
        CylindricalCRAt α R (J (u₀ (g w))) (u₀∘g) (a₀∘g) w := by
    have hOld := hTrace w hw hzero
    have hT : a₀ (g w)=height ∧ u₀ (g w)∈ι '' K := by rw [hGb hw]; exact hOld
    exact ⟨hT.1,hT.2,hNative w ⟨hInclude hw,hzero.le⟩⟩
  have hKeep (A : Set P) (hA : MeasurableSet A) (hSub : A⊆Ub) :=
    native_hofer_C1_base_exact_cutoff_integral_and_energy_from_shared_jets α u₀ a₀
      g g₀ hA (fun _ hw=>hGb (hSub hw).1) (fun _ hw=>hDb (hSub hw).1)
  exact ⟨τ,g,D,hCount,hσ,hGb,hDb,hZ',hWin,fun n=>hCayley (σ n),hValue,hJet,hLower',hNon,hSeam,
    hKeep,hFin,hEnergy⟩

#print axioms actual_native_bishop_countable_refinement_preserves_original_base
end CannasHarness.Smooth.Ch11HoferNativeBoundary
