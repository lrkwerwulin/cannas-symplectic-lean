import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginWindow
import CannasHarness.Chapter11HoferNativeBishopCayleyActualGradientTransfer
import CannasHarness.Chapter11HoferNativeCRActualReflectedLimitEquation

/-! Reflect the actual original rows from the verified genuine closed-left
origin half-window inside its true unchanged compact chart buffer. No
limit differentiability or independent gradient assumptions enter. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

def originChart (B : NativeBishopActualRegularOriginWindow L U) : OpenPartialHomeomorph W (ℝ×M) :=
  B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))

def originCoefficient (B : NativeBishopActualRegularOriginWindow L U) : W→O :=
  B.chart.pulledOperator (nativeHoferAmbientCoordinateJ α X J (ι B.c))

def originCoordinates (B : NativeBishopActualRegularOriginWindow L U) (n : ℕ) : P→W :=
  fun z=>B.originChart.symm (L.trueOriginCayleyRows n z)

structure ActualReflectedRow (B : NativeBishopActualRegularOriginWindow L U) (n : ℕ) : Prop where
  smooth : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (B.originCoordinates n)) (ball (0:P) B.R)
  range : MapsTo (nativeHoferEvenOddExtension (B.originCoordinates n)) (ball (0:P) B.R) (ball (0:W) B.δ)
  trace : ∀ z∈ball (0:P) B.R,z.1=0→(B.originCoordinates n z).2=0
  grad : ∀ z∈ball (0:P) B.R,‖fderiv ℝ (nativeHoferEvenOddExtension (B.originCoordinates n)) z‖≤B.speed
  literal : EqOn (B.originChart∘nativeHoferEvenOddExtension (B.originCoordinates n))
    (L.trueOriginCayleyRows n) (ball (0:P) B.R∩nativeHoferCRClosedLeft)
  equation : ∀ z∈ball (0:P) B.R,
    let f := nativeHoferEvenOddExtension (B.originCoordinates n)
    fderiv ℝ f z domainT=nativeHoferCRSharedReflectedCoefficient B.originCoefficient (B.originCoordinates n) z
      (fderiv ℝ f z domainS)

theorem eventual_actual_true_origin_reflection (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w) :
    ∀ᶠ n in atTop,B.ActualReflectedRow n := by
  let Q := B.originChart
  let C := B.originCoefficient
  let Ω := ball (0:P) B.R
  have hΩ : IsOpen Ω := isOpen_ball
  have hMir : MapsTo nativeHoferSourceMirror Ω Ω :=
    native_hofer_CR_source_mirror_in_fixed_open_window (0:P) rfl B.R
  have hCont : ContinuousOn C Q.source := by
    rw [show Q.source=ball (0:W) B.s from B.source_eq]
    exact B.operator_smooth.continuousOn
  have hSquare : ∀ z∈Q.source,∀ w : W,C z (C z w)=-w :=
    fun z hz=>B.operator_square z (B.source_eq ▸ hz)
  have hStd : ∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ :=
    fun z hz=>B.operator_real z (B.source_eq ▸ hz)
  filter_upwards [B.eventual_original] with n hn
  let a := fun z=>(L.trueOriginCayleyRows n z).1
  let u := fun z=>(L.trueOriginCayleyRows n z).2
  let v := B.originCoordinates n
  let f := nativeHoferEvenOddExtension v
  have ha : ContDiffOn ℝ 1 a (Ω∩nativeHoferCRClosedLeft) := by
    intro z hz
    exact ((L.trueOriginCayleyRows_smoothAt_of_closed_left hr n z hz.2).fst.contDiffAt.of_le
      (show (1:ℕ∞ω)≤∞ by simp)).contDiffWithinAt
  have hu : ContMDiffOn IP IE 1 u (Ω∩nativeHoferCRClosedLeft) := by
    intro z hz
    exact ((L.trueOriginCayleyRows_smoothAt_of_closed_left hr n z hz.2).snd.of_le
      (show (1:ℕ∞ω)≤∞ by simp)).contMDiffWithinAt
  have hL (z : P) (hz : z∈Ω∩nativeHoferCRClosedLeft) :
      L.trueOriginCayleyRows n z∈Q.target ∧ v z∈ball (0:W) B.δ ∧
        DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖≤B.speed :=
    hn.1 z ⟨ball_subset_closedBall hz.1,hz.2⟩
  have hIm : MapsTo (fun z=>(a z,u z)) (Ω∩nativeHoferCRClosedLeft) Q.target :=
    fun z hz=>(hL z hz).1
  have hTrace (z : P) (hz : z∈Ω) (h0 : z.1=0) : (v z).2=0 :=
    congrArg Prod.snd (hn.2 z (ball_subset_closedBall hz) h0).2.2
  have hCR (z : P) (hz : z∈Ω∩nativeHoferCROpenLeft) :
      CylindricalCRAt α X (J (u z)) u a z :=
    L.trueOriginCayleyRows_signed_CR_open_left hr hX hJJ n z hz.2
  obtain ⟨hF,_hIm,hNative,hExact,_hCoef,hEq⟩ :=
    actual_native_hofer_smooth_aligned_chart_reflects_native_curve α X hX J hJ (ι B.c) ι A B.c B.chart
      ⟨B.source_eq,B.forward_smooth,B.inverse_smooth,hCont,hSquare,hStd⟩ u a hΩ hMir ha hu hIm hTrace hCR
  have hR : MapsTo f Ω (ball (0:W) B.δ) := by
    intro z hz
    by_cases hzL : z.1≤0
    · rw [show f z=v z from native_hofer_even_odd_left v hzL]
      exact (hL z ⟨hz,hzL⟩).2.1
    · have hRz : 0≤z.1 := (lt_of_not_ge hzL).le
      have hw := native_hofer_source_mirror_maps_closed_pieces hMir ⟨hz,hRz⟩
      rw [show f z=nativeHoferTargetConjugation (v (nativeHoferSourceMirror z)) from
          native_hofer_even_odd_right v hTrace hz hRz,mem_ball_zero_iff,
        native_hofer_target_conjugation_norm_apply]
      exact mem_ball_zero_iff.mp (hL _ hw).2.1
  have hSpeed := actual_native_hofer_Cayley_gradient_cap_survives_true_reflection
    v hΩ hMir hF B.speed (fun z hz=>(hL z hz).2.2)
  exact ⟨hF,hR,hTrace,hSpeed,hExact,hEq⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.eventual_actual_true_origin_reflection
end CannasHarness.Smooth.Ch11HoferNativeBubble
