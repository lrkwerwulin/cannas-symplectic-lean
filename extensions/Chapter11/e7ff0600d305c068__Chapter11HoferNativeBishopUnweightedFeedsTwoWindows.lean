import CannasHarness.Chapter11HoferNativeBishopFullChartUnweightedSpeed

/-! All selected terms are actual members of the original given
Bishop family. The maximum selection supplies the former pre-Cayley
gradient-tail input of the two-window theorem (with B=2) on the
whole closed side of each selected Cayley chart. The geometric and
coefficient inputs of the actual local boundary theorem remain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "L" => P→L[ℝ]W
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def NativeFixedCharacteristicBishopFamily.reindex
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (σ : ℕ→ℕ) :
    NativeFixedCharacteristicBishopFamily α X J r ι K where
  projection := F.projection∘σ
  height := F.height∘σ
  filling := F.filling∘σ
  boundaryHeight := F.boundaryHeight∘σ
  neighborhood := F.neighborhood∘σ
  isOpen_neighborhood n := F.isOpen_neighborhood (σ n)
  roundClosed_subset n := F.roundClosed_subset (σ n)
  projection_smooth n := F.projection_smooth (σ n)
  height_smooth n := F.height_smooth (σ n)
  filling_smooth n := F.filling_smooth (σ n)
  disk_CR n := F.disk_CR (σ n)
  disk_constant_height n := F.disk_constant_height (σ n)
  filling_injective n := F.filling_injective (σ n)
  filling_image n := F.filling_image (σ n)
  boundary_filling n := F.boundary_filling (σ n)

theorem actual_native_bishop_unweighted_reindexed_preCayley_full_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (S : NativeHoferUnweightedDiskSelection r
      (fun n z=>‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (τ : ℕ→ℕ) :
    let F' := F.reindex (fun n=>τ n+S.tail)
    ∀ n z,z.1≤0→
      S.scale (τ n)*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F' height Q.symm n)
        (nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n))) z)‖≤2 := by
  dsimp only
  intro n z hz
  have hZ := actual_native_bishop_Cayley_closed_left_maps_true_disk hr
    (S.scale (τ n)) (S.scale_pos (τ n)) (S.center (τ n)) hz
  exact S.full_closed_disk_cap (τ n) _ hZ

theorem actual_native_bishop_unweighted_selection_supplies_two_window_C1
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (height : ℝ) (center : P) {u a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) u a)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (nativeHoferBishopBeforeCayleyInChart F height
        (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm n) z‖))
    (τ : ℕ→ℕ) (hτ : StrictMono τ)
    (p₁ p₂ : P) (hp₁ : p₁.1=0) (hp₂ : p₂.1=0)
    (R₁ R₂ : ℝ) (hR₁ : 0<R₁) (hR₂ : 0<R₂) (compactRadius : ℝ) (hBuffer : compactRadius<u)
    (M₁ D₂ : NNReal)
    (hSize₁ : (M₁:ℝ)*(4:ℝ)*R₁≤(1/4:ℝ))
    (hSize₂ : (M₁:ℝ)*(4:ℝ)*R₂≤(1/4:ℝ))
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
      let F' := F.reindex (fun n=>τ n+S.tail)
      let U := ball p₁ R₁∪ball p₂ R₂
      ∀ n z,z∈U∩nativeHoferCRClosedLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F' (S.center∘τ) (S.scale∘τ) height n z,
        nativeHoferBishopCayleyProjection F' (S.center∘τ) (S.scale∘τ) n z)
      y∈Q.target ∧ ‖Q.symm y‖≤compactRadius)
    (hSlice : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p₁ R₁∪ball p₂ R₂→z.1=0→
      ∃ s : P,(s,0)∈Q.source ∧ Q (s,0)=(height,ι (F.filling (τ n+S.tail)
        (nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n))) z)))) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let F' := F.reindex (fun n=>τ n+S.tail)
    let v := nativeHoferBishopActualCayleyInChart F' height Q.symm (S.center∘τ) (S.scale∘τ)
    let f := fun n=>nativeHoferEvenOddExtension (v n)
    ∃ (σ : ℕ→ℕ) (g : P→W) (D : P→L),StrictMono (fun n=>τ (σ n)+S.tail) ∧
      NativeHoferCRTwoWindowC1Limit p₁ p₂ (R₁/128) (R₂/128) (closedBall (0:W) compactRadius) 4 f σ g D ∧
      EqOn (nativeHoferEvenOddExtension g) g (closedBall p₁ (R₁/128)∪closedBall p₂ (R₂/128)) ∧
      (∀ z∈closedBall p₁ (R₁/128)∪closedBall p₂ (R₂/128),z.1=0→(g z).2=0) ∧
      (∀ z∈ball p₁ (R₁/128)∪ball p₂ (R₂/128),
        fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let F' := F.reindex (fun n=>τ n+S.tail)
  let b := S.center∘τ
  let ρ := S.scale∘τ
  have hCap := actual_native_bishop_unweighted_reindexed_preCayley_full_cap F hr height Q S τ
  have hFour : (2*(2:NNReal))=4 := by norm_num
  have hFourR : ((2*(2:NNReal)):ℝ)=4 := by norm_num
  have hs₁ : (M₁:ℝ)*((2*(2:NNReal)):ℝ)*R₁≤(1/4:ℝ) := hFourR.symm ▸ hSize₁
  have hs₂ : (M₁:ℝ)*((2*(2:NNReal)):ℝ)*R₂≤(1/4:ℝ) := hFourR.symm ▸ hSize₂
  obtain ⟨σ,g,D,h,hReal,hTrace,hCR⟩ := actual_native_bishop_Cayley_two_real_windows_common_C1
    F' hr hX hJ₀ hJ₂ b ρ (fun n=>S.scale_pos (τ n)) anchor height center q p₁ p₂ hp₁ hp₂
    R₁ R₂ hR₁ hR₂ compactRadius hBuffer 2 M₁ D₂ hs₁ hs₂ hChart hTarget hIm hSlice
    (Eventually.of_forall (fun n z hz=>hCap n z hz.2))
  have hσ : StrictMono (fun n=>τ (σ n)+S.tail) :=
    fun _ _ hi=>Nat.add_lt_add_right (hτ (h.first.strict_subsequence hi)) _
  exact ⟨σ,g,D,hσ,hFour ▸ h,hReal,hTrace,hCR⟩

#print axioms actual_native_bishop_unweighted_reindexed_preCayley_full_cap
#print axioms actual_native_bishop_unweighted_selection_supplies_two_window_C1
end CannasHarness.Smooth.Ch11HoferNativeBubble
