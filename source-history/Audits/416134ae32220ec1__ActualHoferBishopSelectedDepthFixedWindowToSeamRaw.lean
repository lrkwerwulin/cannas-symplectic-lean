import CannasHarness.Chapter11HoferNativeBishopActualMovingCenterFixedMargin

/-! Literal nested original selected indexes, true complex radius,
actual seam chart, and original disk outward radial derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 38000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
open Set Metric Filter Function Manifold Complex
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {i : P→M} {K : Set P}

theorem actual_bishop_selected_positive_radial_depth_given_window_to_true_outward_raw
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
    (z₀ : P) (hz₀ : z₀.1=0) (γ d : ℝ) (hd : 0<d) (hCap : max d |z₀.2|<γ)
    (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→(P→L[ℝ]W))
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      NativeHoferCRFixedWindowC1Limit z₀ γ C N
        (fun n=>nativeHoferEvenOddExtension
          (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let F' := F.reindex (fun n=>n+S.tail)
      ∀ n x,x∈ball z₀ γ∩{w : P|w.1<0}→
        let v := (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) x,
          nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) x)
        v∈Q.target ∧ Q.symm v∈C)
    (hDepth : Tendsto (fun n=>(r-‖Complex.equivRealProdCLM.symm (S.center (σ n))‖)/S.scale (σ n))
      atTop (𝓝 d)) :
    StrictMono (fun n=>σ n+S.tail) ∧ ((-d,0):P)∈ball z₀ γ∩{w : P|w.1<0} ∧
      (1:ℝ)/2≤‖fderiv ℝ g (-d,0)‖ ∧
      ∃ z∈ball z₀ γ,z.1=0 ∧ ∃ η>0,∀ᶠ n in atTop,
        let j := σ n
        let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir (S.center j))
        η≤fderiv ℝ (fun w=>F.height (j+S.tail) (T w)-(F.boundaryHeight (j+S.tail)-height)) z (1,0) ∧
        η/(S.scale j)≤fderiv ℝ (F.height (j+S.tail)) (T z) (r⁻¹ • T z) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let F' := F.reindex (fun n=>n+S.tail)
  obtain ⟨hσ,_,_,hx,_,hNorm⟩ :=
    actual_native_bishop_same_selected_center_finite_positive_depth_in_given_C1_window F hr height Q hChart.2.1
      S z₀ hz₀ γ d hd hCap C N σ g D hLim (fun n x hx=>(hCore n x hx).1) hDepth
  have hNZ : fderiv ℝ g (-d,0)≠0 := by
    intro h
    rw [h,norm_zero] at hNorm
    norm_num at hNorm
  obtain ⟨z,hz,hSeam,hGap,_⟩ :=
    actual_native_bishop_same_Cayley_nonzero_strict_left_jet_forces_some_seam_outward_gap F'
      hr hα hX hJ₀ hJ₂ hJ S.center S.scale S.scale_pos S.scale_zero height anchor p q hChart
      z₀ hz₀ γ C N hC hCQ σ g D hLim hCore (-d,0) hx hNZ
  exact ⟨hσ,hx,hNorm,z,hz,hSeam,hGap⟩

#print axioms actual_bishop_selected_positive_radial_depth_given_window_to_true_outward_raw
end CannasHarness.Smooth.Ch11HoferNativeBoundary
