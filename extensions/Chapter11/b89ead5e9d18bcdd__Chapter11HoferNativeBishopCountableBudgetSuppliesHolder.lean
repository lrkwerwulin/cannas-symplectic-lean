import CannasHarness.Chapter11HoferNativeBishopCayleyReflectedRowsFromBudgets

/-! Original closed windows can be certified on a definite smaller
radius chosen from their actual original speed budgets. The one
fixed B supplies both derivative bounds from a compact coordinate
buffer; the Hölder moduli are proved for all original rows, before
any extraction, and feed the existing countable diagonal unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_countable_Cayley_original_speed_supplies_window_half_holder
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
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
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N i:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let f := fun n=>nativeHoferEvenOddExtension (v n)
    ∃ (M₁ : NNReal) (A : ℕ→ℝ),
      let ε := fun i=>nativeHoferCRBudgetRadius (R i) M₁ (2*N i)/128
      let V := ⋃ i,ball (p i) (ε i)
      (∀ i,0<ε i ∧ closedBall (p i) (ε i)⊆ball (p i) (R i)) ∧
      (∀ i,0≤A i) ∧
      (∀ i n,ContDiffOn ℝ 1 (f n) (ball (p i) (R i))) ∧
      (∀ i n,MapsTo (f n) (closedBall (p i) (ε i)) (closedBall (0:W) d₀)) ∧
      (∀ i n z,z∈closedBall (p i) (ε i)→‖fderiv ℝ (f n) z‖≤((2*N i:NNReal):ℝ)) ∧
      (∀ i n z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤A i*Real.sqrt (dist z w)) ∧
      (∀ n z,z∈V∩nativeHoferCROpenLeft→(nativeHoferBishopCayleyFixedHeight F b ρ height n z,
        nativeHoferBishopCayleyProjection F b ρ n z)∈Q.target) ∧
      (∀ n z,z∈V→fderiv ℝ (f n) z domainT=
        nativeHoferCRSharedReflectedCoefficient C (v n) z (fderiv ℝ (f n) z domainS)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  obtain ⟨hQs,hFor,hBack,hC,hSq,hStd,hSlice⟩ := hChart
  have hCs : ContDiffOn ℝ ∞ C (ball (0:W) s) := hQs ▸ hC
  have hCd : ContDiffOn ℝ ∞ C (ball (0:W) d) := hCs.mono (ball_subset_ball hds.le)
  obtain ⟨M₁,D₂,hTarget⟩ := actual_native_hofer_fixed_target_compact_reflected_jet_caps C s d hds hCs
  let B₁ := fun i=>nativeHoferCRBudgetRadius (R i) M₁ (2*N i)
  let ε := fun i=>B₁ i/128
  have hSizes (i : ℕ) : 0<B₁ i ∧ B₁ i≤R i ∧ (M₁:ℝ)*((2*N i:NNReal):ℝ)*B₁ i≤(1/4:ℝ) :=
    native_hofer_CR_positive_budget_radius (R i) (hR i) M₁ (2*N i)
  have hPad (i : ℕ) : 0<ε i ∧ closedBall (p i) (ε i)⊆ball (p i) (R i) := by
    have hB := hSizes i
    exact ⟨div_pos hB.1 (by norm_num),closedBall_subset_ball (by dsimp [ε]; linarith [hB.1,hB.2.1])⟩
  have hRows (i : ℕ) :=
    actual_native_bishop_Cayley_reflected_rows_from_native_budgets F hr hX hJ₀ hJ₂ b ρ hρ
      anchor height center q (p i) (hp i) (R i) d₀ (N i)
      ⟨hQs,hFor,hBack,hC.continuousOn,hSq,hStd,hSlice⟩ (hIm i) (hFill i) (hGrad i)
  have hExist (i : ℕ) :
      ∃ A : ℝ,0≤A ∧ ∀ n z,z∈closedBall (p i) (ε i)→∀ w,w∈closedBall (p i) (ε i)→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤A*Real.sqrt (dist z w) := by
    have hb : ball (p i) (B₁ i)⊆ball (p i) (R i) := ball_subset_ball (hSizes i).2.1
    have hs := hRows i
    exact actual_native_hofer_CR_fixed_pointwise_family_has_original_half_holder (p i) (hp i)
      (B₁ i) (hSizes i).1 C v d hCd
      (fun y hy=>hStd y (hQs.symm ▸ ball_subset_ball hds.le hy))
      (fun n z hz=>hs.1 n z (hb hz)) (fun n=>(hs.2.1 n).mono hb)
      (fun n=>((hs.2.2.1 n).mono_left hb).mono_right (closedBall_subset_ball hd₀))
      M₁ (2*N i) D₂ (hSizes i).2.2
      (fun n z hz=>hs.2.2.2.1 n z (hb hz)) (fun side y hy=>hTarget side y (ball_subset_closedBall hy))
      (fun n z hz=>hs.2.2.2.2 n z (hb hz))
  choose A hA hMod using hExist
  refine ⟨M₁,A,hPad,hA,fun i=>(hRows i).2.1,
    fun i n=>((hRows i).2.2.1 n).mono_left (hPad i).2,
    fun i n z hz=>(hRows i).2.2.2.1 n z ((hPad i).2 hz),hMod,?_,?_⟩
  · intro n z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    exact (hIm i n z ((hPad i).2 (ball_subset_closedBall hi)) (show z.1<0 from hz.2).le).1
  · intro n z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (hRows i).2.2.2.2 n z ((hPad i).2 (ball_subset_closedBall hi))

#print axioms actual_native_bishop_countable_Cayley_original_speed_supplies_window_half_holder
end CannasHarness.Smooth.Ch11HoferNativeBoundary
