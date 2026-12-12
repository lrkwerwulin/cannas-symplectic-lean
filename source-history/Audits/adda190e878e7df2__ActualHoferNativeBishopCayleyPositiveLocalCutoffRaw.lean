import CannasHarness.Chapter11HoferNativeBishopSameCayleyPositiveLeftEnergy

/-! Literal original reindexing, actual moving disk centers, actual
target form, actual selected cutoff, and positive original volume
integral in the covered strict-left portion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 29000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
open Set Metric Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
open Ch11HoferNativeBubble Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleyPositiveLocalCutoffRaw
local notation "P" => ℝ×ℝ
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

theorem actual_same_real_center_forces_strict_cutoff_energy
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (anchor : M) (height : ℝ) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (fun w=>(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm
        (F.height n w-(F.boundaryHeight n-height),F.projection n w)) z‖))
    (τ : ℕ→ℕ) (hτ : StrictMono τ) (x : P)
    (hZ : Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))) atTop (𝓝 x))
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (hx : x∈ball p₁ ε₁∪ball p₂ ε₂)
    (hIm : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p₁ ε₁∪ball p₂ ε₂→z.1≤0→
      let k := τ n+S.tail
      let T := nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n)))
      (F.height k (T z)-(F.boundaryHeight k-height),F.projection k (T z))∈Q.target)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v (n : ℕ) (z : P) :=
        let k := τ n+S.tail
        let T := nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n)))
        Q.symm (F.height k (T z)-(F.boundaryHeight k-height),F.projection k (T z))
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C 4 (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCR : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩{w : P|w.1<0},
      fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z (1,0))) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let β : Form W W 1 := fun y=>strictHoferCutoff.toFun (Q y).1 • Form.pullback (E:=W) (fun w=>(Q w).2) α y
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    ∀ δ>0,
      let A := ((ball p₁ ε₁∪ball p₂ ε₂)∩{z : P|z.1<0})∩ball x δ
      let T n := nativeCayleyDiskChart r (S.scale (τ (σ n))) (nativeCayleyRadialDir (S.center (τ (σ n))))
      let e n := let k := τ (σ n)+S.tail
        actualOpenDomainHoferEnergy α (fun z=>F.projection k (T n z))
          (fun z=>F.height k (T n z)-(F.boundaryHeight k-height)) A
      let EL := ∫⁻ w in A,ENNReal.ofReal
        (Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative β)) w (1,0) (0,1)) ∂volume
      (∃ z∈A,(1/16:ℝ)<‖fderiv ℝ g z‖) ∧ 0<EL ∧
      EL≤liminf e atTop ∧ liminf e atTop≤cap ∧ cap<(∞:ℝ≥0∞) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let F' := F.reindex (fun n=>τ n+S.tail)
  let b := S.center∘τ
  let ρ := S.scale∘τ
  obtain ⟨_,hXL,_,hD,_⟩ := actual_native_bishop_Cayley_same_chart_sequence_nonconstant_left_limit
    F hr height Q hChart.2 S τ hτ x hZ p₁ p₂ ε₁ ε₂ C hCQ hx (fun n z hz=>hIm n z hz.1 hz.2) σ g D hC
  have hPos := actual_native_bishop_same_Cayley_C1_limit_strict_cutoff_pos_near_actual_center
    F' hr hα hR hJ₀ hJ₂ hJP hV₀ hι hK hKV b ρ (fun n=>S.scale_pos (τ n))
    anchor height p q hChart p₁ p₂ ε₁ ε₂ C 4 hCQ σ g D hC
    (fun n z hz=>hIm (σ n) z hz.1 (show z.1<0 from hz.2).le) hCR x hx hXL hD
  dsimp only
  intro δ hδ
  obtain ⟨⟨z,hz,hZD,_⟩,hP,hS,hL,hC',hFin⟩ := hPos δ hδ
  exact ⟨⟨z,hz,hZD⟩,hP,hS.trans hL,hC',hFin⟩

#print axioms actual_same_real_center_forces_strict_cutoff_energy
end ActualHoferNativeBishopCayleyPositiveLocalCutoffRaw
