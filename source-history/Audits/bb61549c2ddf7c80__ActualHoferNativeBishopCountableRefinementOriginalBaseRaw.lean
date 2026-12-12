import CannasHarness.Chapter11HoferNativeBishopCountableRefinementPreservesBase

/-! Original literal normalized Cayley family, absolute composed
indices, actual native center and both signed cutoff integrals
over the same genuine retained base. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBubble
open Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCountableRefinementOriginalBaseRaw
local notation "P" => ℝ×ℝ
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

theorem actual_same_selected_original_base_center_trace_and_cutoff_after_countable_diagonal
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
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C₀ N₀ (fun j=>nativeHoferEvenOddExtension (v j)) μ g₀ D₀)
    (hBaseCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈(ball p₁ ε₁∪ball p₂ ε₂)∩{w : P|w.1<0}→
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
      let v (j : ℕ) (z : P) := let n := μ j
        let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      (∀ i j,ContDiffOn ℝ 1 (f j) (U₀ i)) ∧
      (∀ i j,MapsTo (f j) (closedBall (p i) (ε i)) (C i)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→‖fderiv ℝ (f j) z‖≤(N i:ℝ)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
          ‖fderiv ℝ (f j) z-fderiv ℝ (f j) w‖≤B₀ i*Real.sqrt (dist z w)))
    (hImages : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := (⋃ i,ball (p i) (ε i))∩{w : P|w.1<0}
      ∀ j z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height (μ j) z,
        nativeHoferBishopCayleyProjection F b ρ (μ j) z)∈Q.target)
    (hCR : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      let v (j : ℕ) (z : P) := let n := μ j
        let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      ∀ j z,z∈(⋃ i,ball (p i) (ε i))→
        fderiv ℝ (f j) z (0,1)=nativeHoferCRSharedReflectedCoefficient B (v j) z (fderiv ℝ (f j) z (1,0)))
    (hInclude : ball p₁ ε₁∪ball p₂ ε₂⊆⋃ i,ball (p i) (ε i))
    (hInside : ∀ j,b j∈nativeHoferRoundDisk r) (x : P)
    (hx : x∈ball p₁ ε₁∪ball p₂ ε₂)
    (hZ : Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (ρ (μ n)) (b (μ n))) atTop (𝓝 x))
    (hLower : (1/8:ℝ)≤‖fderiv ℝ g₀ x‖) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let Vb := ball p₁ ε₁∪ball p₂ ε₂
    let V := ⋃ i,ball (p i) (ε i)
    let Ub := Vb∩{w : P|w.1<0}
    let U := V∩{w : P|w.1<0}
    let z0 := fun j=>nativeCayleyOriginalCenterPoint r (ρ j) (b j)
    let β (d : AdmissibleHoferCutoff) : Form W W 1 :=
      fun y=>d.toFun (Q y).1 • Form.pullback (E:=W) (fun w=>(Q w).2) α y
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    ∃ (τ : ℕ→ℕ) (g : P→W),StrictMono (μ∘τ) ∧ ContDiffOn ℝ 1 g V ∧
      EqOn g g₀ Vb ∧ EqOn (fderiv ℝ g) (fderiv ℝ g₀) Vb ∧
      (∃ i,x∈ball (p i) (ε i) ∧ ∀ᶠ n in atTop,z0 (μ (τ n))∈Vb∩ball (p i) (ε i)) ∧
      (∀ n,(z0 (μ (τ n))).1<0 ∧
        nativeCayleyDiskChart r (ρ (μ (τ n))) (nativeCayleyRadialDir (b (μ (τ n)))) (z0 (μ (τ n)))=b (μ (τ n))) ∧
      (1/8:ℝ)≤‖fderiv ℝ g x‖ ∧
      (∀ δ>0,∃ y∈Ub∩ball x δ,Q (g y)≠Q (g x)) ∧
      (∀ y∈Vb,y.1=0→∃ k∈K,Q (g y)=(height,ι k)) ∧
      (∀ d : AdmissibleHoferCutoff,
        (∫⁻ w in Ub,ENNReal.ofReal
          (Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative (β d))) w (1,0) (0,1)) ∂volume)=
        ∫⁻ w in Ub,ENNReal.ofReal
          (Form.eval₂ (Form.pullback (E:=P) g₀ (Form.exteriorDerivative (β d))) w (1,0) (0,1)) ∂volume) ∧
      let EL := ⨆ d : AdmissibleHoferCutoff,∫⁻ w in U,ENNReal.ofReal
        (Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative (β d))) w (1,0) (0,1)) ∂volume
      let e n := let m := μ (τ n)
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        actualOpenDomainHoferEnergy α (fun w=>F.projection m (T w))
          (fun w=>F.height m (T w)-(F.boundaryHeight m-height)) U
      EL≤liminf e atTop ∧ liminf e atTop≤cap ∧ cap<(∞:ℝ≥0∞) := by
  let Vb := ball p₁ ε₁∪ball p₂ ε₂
  let V := ⋃ i,ball (p i) (ε i)
  let Ub := Vb∩{w : P|w.1<0}
  let U := V∩{w : P|w.1<0}
  have hU : IsOpen U := (isOpen_iUnion (fun _=>isOpen_ball)).inter native_hofer_CR_open_left_isOpen
  have hUb : IsOpen Ub := (isOpen_ball.union isOpen_ball).inter native_hofer_CR_open_left_isOpen
  obtain ⟨τ,g,D,h,hσ,hG,hD,_,hWin,hInv,_,_,hNorm,hNon,hSeam,hEq,hFin,hEnergy⟩ :=
    actual_native_bishop_countable_refinement_preserves_original_base F hr hα hR hJ₀ hJ₂ hJP hV₀ hι hK hKV
      b ρ hρ anchor height c q hChart p₁ p₂ ε₁ ε₂ C₀ N₀ hComp₀ hC₀ μ g₀ D₀ hBase hBaseCore
      p ε C N U₀ B₀ hp hOpen hPad hCompact hC hB₀ hInputs hImages hCR hInclude hInside x hx hZ hLower
  obtain ⟨hLo,hHi⟩ := hEnergy U hU.measurableSet Subset.rfl
  refine ⟨τ,g,hσ,h.actual_c1,hG,hD,hWin,hInv,hNorm,hNon,?_,(hEq Ub hUb.measurableSet Subset.rfl).1,hLo,hHi,hFin⟩
  intro z hz hzero
  obtain ⟨ha,⟨k,hk,hu⟩,_⟩ := hSeam z hz hzero
  exact ⟨k,hk,Prod.ext ha hu.symm⟩

#print axioms actual_same_selected_original_base_center_trace_and_cutoff_after_countable_diagonal
end ActualHoferNativeBishopCountableRefinementOriginalBaseRaw
