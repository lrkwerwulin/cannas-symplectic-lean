import CannasHarness.Chapter11HoferNativeBishopSameCayleyLeftWindowEnergy

/-! Literal target exterior derivative, true pullback and ordered axes of
the same local Bishop C¹ limit on a measurable subset of the actual
open left window union. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleyLocalLeftEnergyRaw
local notation "P" => ℝ×ℝ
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

theorem actual_same_Cayley_left_window_cutoff_integral
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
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
    (A : Set P) (hA : MeasurableSet A)
    (hAU : A⊆(ball p₁ ε₁∪ball p₂ ε₂)∩{z : P|z.1<0}) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let density (c : AdmissibleHoferCutoff) (z : P) :=
      let β : Form W W 1 := fun y=>c.toFun (Q y).1 • Form.pullback (E:=W) (fun w=>(Q w).2) α y
      Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative β)) z (1,0) (0,1)
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let e n := actualOpenDomainHoferEnergy α (nativeHoferBishopCayleyProjection F b ρ (σ n))
      (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) A
    (∀ z∈A,∀ c : AdmissibleHoferCutoff,0≤density c z) ∧
    cap<(∞:ℝ≥0∞) ∧ liminf e atTop≤cap ∧
    ∀ c : AdmissibleHoferCutoff,(∫⁻ z in A,ENNReal.ofReal (density c z) ∂volume)≤liminf e atTop := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  obtain ⟨hSign,hFinite,hBounds⟩ :=
    actual_native_bishop_same_Cayley_C1_limit_local_left_Hofer_energy F hr hα hR hJ₀ hJ₂ hJP
      hV₀ hι hK hKV b ρ hρ anchor height p q hChart p₁ p₂ ε₁ ε₂ K' N hK' σ g D hC hImg hLimitCR
  obtain ⟨hLower,hUpper⟩ := hBounds A hA hAU
  refine ⟨fun z hz c=>hSign z (hAU hz) c,hFinite,hUpper,?_⟩
  intro c
  exact (le_iSup (fun c : AdmissibleHoferCutoff=>
    ∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α (fun y=>(Q y).2) (fun y=>(Q y).1) g c z) ∂volume) c).trans hLower

#print axioms actual_same_Cayley_left_window_cutoff_integral
end ActualHoferNativeBishopCayleyLocalLeftEnergyRaw
