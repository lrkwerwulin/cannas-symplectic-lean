import CannasHarness.Chapter11HoferNativeBishopCountableCayleyCoveredEnergy

/-! True original reindexing, uniform actual derivative on every
genuinely nested closed window, and original cutoff integral on the
entire supplied strict-left union, with no enlarged coverage. -/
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
namespace ActualHoferNativeBishopCountableCayleyClosedExhaustionRaw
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

theorem actual_one_original_Cayley_subsequence_on_supplied_nested_disk_exhaustion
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
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      (∀ i j,ContDiffOn ℝ 1 (f j) (U₀ i)) ∧
      (∀ i j,MapsTo (f j) (closedBall (p i) (ε i)) (C i)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→‖fderiv ℝ (f j) z‖≤(N i:ℝ)) ∧
      (∀ i j z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
          ‖fderiv ℝ (f j) z-fderiv ℝ (f j) w‖≤B₀ i*Real.sqrt (dist z w)))
    (hImages : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := (⋃ i,ball (p i) (ε i))∩{w : P|w.1<0}
      ∀ j z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height j z,
        nativeHoferBishopCayleyProjection F b ρ j z)∈Q.target)
    (hCR : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      let f := fun j=>nativeHoferEvenOddExtension (v j)
      ∀ j z,z∈(⋃ i,ball (p i) (ε i))→
        fderiv ℝ (f j) z (0,1)=nativeHoferCRSharedReflectedCoefficient B (v j) z (fderiv ℝ (f j) z (1,0)))
    (hNest : ∀ i,closedBall (p i) (ε i)⊆ball (p (i+1)) (ε (i+1))) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let V := ⋃ i,ball (p i) (ε i)
    let U := V∩{w : P|w.1<0}
    let β (d : AdmissibleHoferCutoff) : Form W W 1 :=
      fun y=>d.toFun (Q y).1 • Form.pullback (E:=W) (fun w=>(Q w).2) α y
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let f (n : ℕ) := nativeHoferEvenOddExtension (fun z=>
      let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z)))
    ∃ (σ : ℕ→ℕ) (g : P→W),StrictMono σ ∧ ContDiffOn ℝ 1 g V ∧
      U=(⋃ i,closedBall (p i) (ε i)∩{w : P|w.1<0}) ∧
      (∀ i,TendstoUniformlyOn (fun n=>f (σ n)) g atTop (closedBall (p i) (ε i)) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (f (σ n))) (fderiv ℝ g) atTop (closedBall (p i) (ε i))) ∧
      (∀ w∈V∩{w : P|w.1≤0},
        CylindricalCRAt α R (J (Q (g w)).2) (fun z=>(Q (g z)).2) (fun z=>(Q (g z)).1) w) ∧
      let EL := ⨆ d : AdmissibleHoferCutoff,∫⁻ w in U,ENNReal.ofReal
        (Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative (β d))) w (1,0) (0,1)) ∂volume
      let e n := let m := σ n
        let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
        actualOpenDomainHoferEnergy α (fun w=>F.projection m (T w))
          (fun w=>F.height m (T w)-(F.boundaryHeight m-height)) U
      EL≤liminf e atTop ∧ liminf e atTop≤cap ∧ cap<(∞:ℝ≥0∞) := by
  let V := ⋃ i,ball (p i) (ε i)
  let U := V∩{w : P|w.1<0}
  have hU : IsOpen U := (isOpen_iUnion (fun _=>isOpen_ball)).inter native_hofer_CR_open_left_isOpen
  obtain ⟨σ,g,D,h,_,hNative,_,hFin,hEnergy⟩ := actual_native_bishop_countable_same_Cayley_C1_CR_and_covered_finite_energy
    F hr hα hR hJ₀ hJ₂ hJP hV₀ hι hK hKV b ρ hρ anchor height c q hChart
    p ε C N U₀ B₀ hp hOpen hPad hCompact hC hB₀ hInputs hImages hCR
  have hCov : U=(⋃ i,closedBall (p i) (ε i)∩{w : P|w.1<0}) := by
    ext w
    constructor
    · rintro ⟨hw,hwL⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i,ball_subset_closedBall hi,hwL⟩
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      exact ⟨mem_iUnion.mpr ⟨i+1,hNest i hi.1⟩,hi.2⟩
  obtain ⟨hLo,hHi⟩ := hEnergy U hU.measurableSet (Subset.rfl)
  refine ⟨σ,g,h.original_subsequence,h.actual_c1,hCov,?_,hNative,hLo,hHi,hFin⟩
  intro i
  refine ⟨(h.every_window i).values_uniform,(h.every_window i).derivatives_uniform.congr_right ?_⟩
  intro z hz
  exact (h.true_derivative z (mem_iUnion.mpr ⟨i+1,hNest i hz⟩)).fderiv.symm

#print axioms actual_one_original_Cayley_subsequence_on_supplied_nested_disk_exhaustion
end ActualHoferNativeBishopCountableCayleyClosedExhaustionRaw
