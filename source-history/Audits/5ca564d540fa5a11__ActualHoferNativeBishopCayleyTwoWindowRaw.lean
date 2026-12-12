import CannasHarness.Chapter11HoferNativeBishopCayleyTwoFixedC1Windows

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
namespace ActualHoferNativeBishopCayleyTwoWindowRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_Cayley_reparametrized_Bishop_members_one_true_C1_limit_on_both_windows
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {u a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) u a)
    (p₁ p₂ : P) (hp₁ : p₁.1=0) (hp₂ : p₂.1=0)
    (R₁ R₂ : ℝ) (hR₁ : 0<R₁) (hR₂ : 0<R₂) (compactRadius : ℝ) (hBuffer : compactRadius<u)
    (B M₁ D₂ : NNReal)
    (hSize₁ : (M₁:ℝ)*((2*B:NNReal):ℝ)*R₁≤(1/4:ℝ))
    (hSize₂ : (M₁:ℝ)*((2*B:NNReal):ℝ)*R₂≤(1/4:ℝ))
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
              Q.source=ball (0:W) u ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
              ContDiffOn ℝ ∞ C Q.source ∧ (∀ z∈Q.source,∀ w : W,C z (C z w)=-w) ∧
              (∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ))
    (hTarget : let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ∀ (side : Bool) y,y∈ball (0:W) u→
      ‖fderiv ℝ (nativeHoferCRTargetSide C side) y‖≤(M₁:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C side)) y w‖≤(D₂:ℝ)*‖w‖)
    (hIm : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := ball p₁ R₁∪ball p₂ R₂
      ∀ n z,z∈U∩nativeHoferCRClosedLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target ∧ ‖Q.symm y‖≤compactRadius)
    (hSlice : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p₁ R₁∪ball p₂ R₂→z.1=0→
      ∃ s : P,(s,0)∈Q.source ∧ Q (s,0)=(height,ι (F.filling n
        (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z))))
    (hGradTail : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ᶠ n in atTop,∀ z∈(ball p₁ R₁∪ball p₂ R₂)∩nativeHoferCRClosedLeft,
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(B:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let f := fun n=>nativeHoferEvenOddExtension (fun z=>
      Q.symm (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z)))
    let S := closedBall p₁ (R₁/128)∪closedBall p₂ (R₂/128)
    let V := ball p₁ (R₁/128)∪ball p₂ (R₂/128)
    ∃ (σ : ℕ→ℕ) (g : P→W) (D : P→L),StrictMono σ ∧
      TendstoUniformlyOn (fun n=>f (σ n)) g atTop S ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f (σ n))) D atTop S ∧
      (∀ z∈V,HasFDerivAt g (D z) z) ∧ ContDiffOn ℝ 1 g V ∧
      EqOn (nativeHoferEvenOddExtension g) g S ∧
      (∀ z∈S,z.1=0→(g z).2=0) ∧
      (∀ z∈V,fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z (1,0))) := by
  obtain ⟨σ,g,D,h,hParity,hTrace,hCR⟩ := actual_native_bishop_Cayley_two_real_windows_common_C1
    F hr hX hJ₀ hJ₂ b ρ hρ anchor height center q p₁ p₂ hp₁ hp₂ R₁ R₂ hR₁ hR₂ compactRadius hBuffer
      B M₁ D₂ hSize₁ hSize₂ hChart hTarget hIm hSlice hGradTail
  exact ⟨σ,g,D,h.first.strict_subsequence,h.one_value_limit,h.one_derivative_limit,
    h.actual_union_derivative,h.actual_union_c1,hParity,hTrace,hCR⟩

#print axioms actual_Cayley_reparametrized_Bishop_members_one_true_C1_limit_on_both_windows
end ActualHoferNativeBishopCayleyTwoWindowRaw
