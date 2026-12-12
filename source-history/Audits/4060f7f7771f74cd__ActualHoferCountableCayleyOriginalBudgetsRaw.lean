import CannasHarness.Chapter11HoferNativeBishopCountableBudgetSuppliesHolder

/-! Raw check for actual original all-row modulus and the resulting
one absolute countable diagonal and literal pullback energy on its
covered negative domain. No pre-supplied derivative Hölder modulus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Metric Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferCountableCayleyOriginalBudgetsRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_Cayley_window_budgets_give_half_holder_and_covered_energy
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJP : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {s a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) s a)
    (p : ℕ→P) (hp : ∀ i,(p i).1=0) (R : ℕ→ℝ) (hR : ∀ i,0<R i)
    (d₀ d : ℝ) (hd₀ : d₀<d) (hds : d<s) (N : ℕ→NNReal)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
              Q.source=ball (0:W) s ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
              ContDiffOn ℝ ∞ C Q.source ∧ (∀ z∈Q.source,∀ w : W,C z (C z w)=-w) ∧
              (∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ) ∧
              (∀ y∈ball (0:P) s,Q (y,0)=(height,ι (center+y))))
    (hIm : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ i n z,z∈ball (p i) (R i)→z.1≤0→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target ∧ ‖Q.symm y‖≤d₀)
    (hFill : ∀ i n z,z∈ball (p i) (R i)→z.1=0→
      F.filling n (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)-center∈ball (0:P) s)
    (hGrad : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ i n z,z∈ball (p i) (R i)→z.1≤0→
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N i:ℝ)):
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let v (n : ℕ) (z : P) :=
      let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
    let f := fun n=>nativeHoferEvenOddExtension (v n)
    ∃ (M₁ : NNReal) (A : ℕ→ℝ) (σ : ℕ→ℕ) (g : P→W) (D : P→P→L[ℝ]W),
      let ε := fun i=>nativeHoferCRBudgetRadius (R i) M₁ (2*N i)/128
      let V := ⋃ i,ball (p i) (ε i)
      let U := V∩{z : P|z.1<0}
      let β (d₁ : AdmissibleHoferCutoff) : Form W W 1 :=
        fun y=>d₁.toFun (Q y).1 • Form.pullback (E:=W) (fun w=>(Q w).2) α y
      let EL := ⨆ d₁ : AdmissibleHoferCutoff,∫⁻ w in U,ENNReal.ofReal
        (Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative (β d₁))) w (1,0) (0,1)) ∂volume
      let e n := let T := nativeCayleyDiskChart r (ρ (σ n)) (nativeCayleyRadialDir (b (σ n)))
        actualOpenDomainHoferEnergy α (fun w=>F.projection (σ n) (T w))
          (fun w=>F.height (σ n) (T w)-(F.boundaryHeight (σ n)-height)) U
      let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
      StrictMono σ ∧ ContDiffOn ℝ 1 g V ∧
      (∀ i,
        TendstoUniformlyOn (fun n=>f (σ n)) g atTop (closedBall (p i) (ε i)) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (f (σ n))) D atTop (closedBall (p i) (ε i))) ∧
      (∀ z∈V,HasFDerivAt g (D z) z) ∧
      (∀ i,0<ε i ∧ closedBall (p i) (ε i)⊆ball (p i) (R i)) ∧
      (∀ i n z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤A i*Real.sqrt (dist z w)) ∧
      (∀ z∈V,fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z (1,0))) ∧
      (∀ z∈V∩{w : P|w.1≤0},
        CylindricalCRAt α X (J ((Q (g z)).2)) (fun w=>(Q (g w)).2) (fun w=>(Q (g w)).1) z) ∧
      EL≤liminf e atTop ∧ liminf e atTop≤cap ∧ cap<(∞:ℝ≥0∞) := by
  obtain ⟨M₁,A,hPad,hA,hf,hIm',hGrad',hMod,hLeft,hCR⟩ :=
    actual_native_bishop_countable_Cayley_original_speed_supplies_window_half_holder F hr hX hJ₀ hJ₂
      b ρ hρ anchor height center q p hp R hR d₀ d hd₀ hds N hChart hIm hFill hGrad
  let ε := fun i=>nativeHoferCRBudgetRadius (R i) M₁ (2*N i)/128
  let V := ⋃ i,ball (p i) (ε i)
  let U := V∩{z : P|z.1<0}
  have hU : IsOpen U := (isOpen_iUnion (fun _=>isOpen_ball)).inter native_hofer_CR_open_left_isOpen
  obtain ⟨hQs,hFor,_,hB,_,_,_⟩ := hChart
  obtain ⟨σ,g,D,hLimit,hCRlim,hNative,_,hFin,hEnergy⟩ :=
    actual_native_bishop_countable_same_Cayley_C1_CR_and_covered_finite_energy F hr hα hX hJ₀ hJ₂ hJP
      hV₀ hι hK hKV b ρ hρ anchor height center q ⟨hFor,hB.continuousOn⟩
      p ε (fun _=>closedBall (0:W) d₀) (fun i=>2*N i) (fun i=>ball (p i) (R i)) A
      hp (fun _=>isOpen_ball) (fun i=>(hPad i).2) (fun _=>isCompact_closedBall _ _)
      (fun _=>hQs.symm ▸ closedBall_subset_ball (hd₀.trans hds))
      hA ⟨hf,hIm',hGrad',hMod⟩ hLeft hCR
  obtain ⟨hLo,hHi⟩ := hEnergy U hU.measurableSet Subset.rfl
  exact ⟨M₁,A,σ,g,D,hLimit.original_subsequence,hLimit.actual_c1,
    fun i=>⟨(hLimit.every_window i).values_uniform,(hLimit.every_window i).derivatives_uniform⟩,
    hLimit.true_derivative,hPad,hMod,hCRlim,hNative,hLo,hHi,hFin⟩

#print axioms actual_original_Cayley_window_budgets_give_half_holder_and_covered_energy
end ActualHoferCountableCayleyOriginalBudgetsRaw
