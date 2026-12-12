import CannasHarness.Chapter11HoferNativeBishopActualFillingSeamFromBuffer

/-! One actual compact embedded filling supplies a priori exclusion
near one genuine chart center. On each supplied original Cayley seam
the real lift and derivative-modulus input do not require a separate
hypothesis locating the original filling coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferEmbeddedCompactBishopFillingChartRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_compact_embedded_Bishop_filling_lifts_without_separate_filling_location
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {s a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) s a)
    (p : ℕ→P) (hp : ∀ i,(p i).1=0) (R : ℕ→ℝ) (hR : ∀ i,0<R i)
    (hs : 0<s) (hc : center∈K) (hK : IsCompact K)
    (hEmb : Topology.IsEmbedding (fun k : K=>ι (k : P))) (N : ℕ→NNReal)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
              Q.source=ball (0:W) s ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
              ContDiffOn ℝ ∞ C Q.source ∧ (∀ z∈Q.source,∀ w : W,C z (C z w)=-w) ∧
              (∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ) ∧
              (∀ y∈ball (0:P) s,Q (y,0)=(height,ι (center+y))))
    (hGrad : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ i n z,z∈ball (p i) (R i)→z.1≤0→
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N i:ℝ)):
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let y (n : ℕ) (z : P) := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
    let v n z := Q.symm (y n z)
    let f n := nativeHoferEvenOddExtension (v n)
    ∃ δ : ℝ,0<δ ∧ δ<s ∧ closedBall (0:W) δ⊆Q.source ∧
      (∀ u∈closedBall (0:W) δ,∀ k∈K,k∉ball center s→Q u≠(height,ι k)) ∧
      ((∀ i n z,z∈ball (p i) (R i)→z.1≤0→y n z∈Q.target ∧ ‖v n z‖≤δ) →
        (∀ i n z,z∈ball (p i) (R i)→z.1=0→
          let k := F.filling n (T n z)
          k∈K ∧ k-center∈ball (0:P) s ∧ ‖k-center‖≤δ ∧
            y n z=(height,ι k) ∧ v n z=(k-center,0)) ∧
        ∃ (M₁ : NNReal) (A : ℕ→ℝ),
          let ε := fun i=>nativeHoferCRBudgetRadius (R i) M₁ (2*N i)/128
          let V := ⋃ i,ball (p i) (ε i)
          (∀ i,0<ε i ∧ closedBall (p i) (ε i)⊆ball (p i) (R i)) ∧
          (∀ i n z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
            ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤A i*Real.sqrt (dist z w)) ∧
          ∀ n z,z∈V→fderiv ℝ (f n) z (0,1)=
            nativeHoferCRSharedReflectedCoefficient B (v n) z (fderiv ℝ (f n) z (1,0))) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let y (n : ℕ) (z : P) := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
  have hι : ContinuousOn ι K := continuousOn_iff_continuous_restrict.mpr hEmb.continuous
  have hInj : InjOn ι K := by
    intro x hx w hw h
    exact congrArg Subtype.val (hEmb.injective (a₁:=⟨x,hx⟩) (a₂:=⟨w,hw⟩) h)
  have hData := hChart
  obtain ⟨hQs,_,_,_,_,_,hSlice⟩ := hData
  obtain ⟨δ,hδ,hLift⟩ := actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding
    F hr b ρ hρ Q center height s hs hc hK hι hInj hQs hSlice
  refine ⟨δ,hδ.radius_pos,hδ.radius_lt,hδ.inside_source,?_,?_⟩
  · intro u hu k hk hfar hEq
    exact hδ.away u hu ⟨k,⟨hk,hfar⟩,hEq.symm⟩
  · intro hIm
    have hEdge (i n : ℕ) (z : P) (hz : z∈ball (p i) (R i)) (hzero : z.1=0) :
        let k := F.filling n (T n z)
        k∈K ∧ k-center∈ball (0:P) s ∧ ‖k-center‖≤δ ∧
          y n z=(height,ι k) ∧ Q.symm (y n z)=(k-center,0) := by
      obtain ⟨hy,hsmall⟩ := hIm i n z hz hzero.le
      exact hLift n z hzero hy hsmall
    refine ⟨hEdge,?_⟩
    have hFill (i n : ℕ) (z : P) (hz : z∈ball (p i) (R i)) (hzero : z.1=0) :
        F.filling n (T n z)-center∈ball (0:P) s := (hEdge i n z hz hzero).2.1
    let d := (δ+s)/2
    have hd₀ : δ<d := by dsimp [d]; linarith [hδ.radius_lt]
    have hds : d<s := by dsimp [d]; linarith [hδ.radius_lt]
    obtain ⟨M₁,A,hPad,_,_,_,_,hMod,_,hCR⟩ :=
      actual_native_bishop_countable_Cayley_original_speed_supplies_window_half_holder F hr hX hJ₀ hJ₂
        b ρ hρ anchor height center q p hp R hR δ d hd₀ hds N hChart hIm hFill hGrad
    exact ⟨M₁,A,hPad,hMod,hCR⟩

#print axioms actual_original_compact_embedded_Bishop_filling_lifts_without_separate_filling_location
end ActualHoferEmbeddedCompactBishopFillingChartRaw
