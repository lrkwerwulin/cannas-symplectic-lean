import CannasHarness.Chapter11HoferNativeBishopZeroDepthOriginSeamGap
import CannasHarness.Chapter11HoferNativeBishopSameRadialDepthDivergenceAffinePlane

/-! Literal actual origin/native real axes, same original indexes,
and the separate true affine-plane domain at infinite radial depth. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 2150000
noncomputable section
open Set Filter Function Manifold Metric Complex
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {i : P→M} {K : Set P}

theorem actual_bishop_original_zero_radial_depth_with_chart_gives_actual_origin_outward_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r i K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ y v,Form.eval₁ α y v=0→Form.eval₁ α y (J y v)=0)
    (hJ₂ : ∀ y v,Form.eval₁ α y v=0→J y (J y v)=-v)
    (hJ : ∀ y v,Form.eval₁ α y v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) y v (J y v))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor i height p)
      (nativeHoferChartAdaptedMatrix α X J anchor i height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (S : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      NativeHoferUnweightedDiskSelection r
        (fun n z=>‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (w₀ : P) (γ : ℝ) (hOrigin : ((0,0):P)∈ball w₀ γ) (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→(P→L[ℝ]W))
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      NativeHoferCRFixedWindowC1Limit w₀ γ C N
        (fun n=>nativeHoferEvenOddExtension
          (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      ∀ n x,x∈ball w₀ γ∩{w : P|w.1<0}→
        let v := (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) x,
          nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) x)
        v∈Q.target ∧ Q.symm v∈C)
    (hDepth : Tendsto (fun n=>(r-‖Complex.equivRealProdCLM.symm (S.center (σ n))‖)/S.scale (σ n))
      atTop (𝓝 0)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun z=>(Q (g z)).1
    StrictMono (fun n=>σ n+S.tail) ∧ (1:ℝ)/2≤‖fderiv ℝ g (0,0)‖ ∧
      (∀ n,(nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))).1<0) ∧
      0<fderiv ℝ a (0,0) (1,0) ∧ ∃ η>0,∀ᶠ n in atTop,
        let j := σ n
        let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir (S.center j))
        η≤fderiv ℝ (fun w=>F.height (j+S.tail) (T w)-(F.boundaryHeight (j+S.tail)-height)) (0,0) (1,0) ∧
        η/(S.scale j)≤fderiv ℝ (F.height (j+S.tail)) (T (0,0)) (r⁻¹ • T (0,0)) := by
  obtain ⟨hσ,hJ,hOpen,hA,δ,hδ,hV,hZ,hGap,_⟩ :=
    actual_native_bishop_same_selected_zero_depth_forces_its_real_origin_seam_gap F hr hα hX hJ₀ hJ₂ hJ
      height anchor p q hChart S w₀ γ hOrigin C N hC hCQ σ g D hLim hCore hDepth
  exact ⟨hσ,hJ,hOpen,hA,hGap⟩

theorem actual_original_far_selected_center_plane_coordinates_raw
    {r : ℝ} {g : ℕ→P→ℝ} (hr : 0<r) (S : NativeHoferUnweightedDiskSelection r g)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (h : Tendsto (fun n=>(r-‖Complex.equivRealProdCLM.symm (S.center (σ n))‖)/S.scale (σ n)) atTop atTop) :
    StrictMono (fun n=>σ n+S.tail) ∧
      ∀ R : ℝ,∀ᶠ n in atTop,∀ x∈closedBall ((0,0):P) R,
        let y := S.center (σ n)+S.scale (σ n) • x
        y.1^2+y.2^2<r^2 := by
  obtain ⟨hσ',hCover,_⟩ := S.actual_same_radial_depth_escape_affine_whole_plane hr σ hσ h
  exact ⟨hσ',hCover⟩

#print axioms actual_bishop_original_zero_radial_depth_with_chart_gives_actual_origin_outward_raw
#print axioms actual_original_far_selected_center_plane_coordinates_raw
end CannasHarness.Smooth.Ch11HoferNativeBoundary
