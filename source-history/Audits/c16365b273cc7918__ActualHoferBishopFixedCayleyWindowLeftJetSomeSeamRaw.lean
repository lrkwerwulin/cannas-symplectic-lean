import CannasHarness.Chapter11HoferNativeBishopNonzeroInsideJetSomeSeamGap

/-! The concrete original two axes, the retained actual 1/8 jet
threshold in the given window, and the same original scalar radial
boundary derivative. There is no premise on a derivative at a seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 29000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory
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

theorem actual_same_bishop_native_window_saved_left_jet_to_some_real_seam_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r i K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ y v,Form.eval₁ α y v=0→Form.eval₁ α y (J y v)=0)
    (hJ₂ : ∀ y v,Form.eval₁ α y v=0→J y (J y v)=-v)
    (hJ : ∀ y v,Form.eval₁ α y v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) y v (J y v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor i height p)
      (nativeHoferChartAdaptedMatrix α X J anchor i height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (z₀ : P) (hz₀ : z₀.1=0) (γ : ℝ) (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→(P→L[ℝ]W))
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      NativeHoferCRFixedWindowC1Limit z₀ γ C N
        (fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n y,y∈ball z₀ γ∩{z : P|z.1<0}→
      let v := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) y,
        nativeHoferBishopCayleyProjection F b ρ (σ n) y)
      v∈Q.target ∧ Q.symm v∈C)
    (x : P) (hx : x∈ball z₀ γ∩{z : P|z.1<0}) (hN : (1:ℝ)/8≤‖D x‖) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun y=>(Q (g y)).1
    let u := fun y=>(Q (g y)).2
    let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x (1,0) (0,1)
    ∃ z∈ball z₀ γ,z.1=0 ∧
      (∃ η>0,∀ᶠ n in atTop,
        let j := σ n
        let T := nativeCayleyDiskChart r (ρ j) (nativeCayleyRadialDir (b j))
        η≤fderiv ℝ (fun y=>F.height j (T y)-(F.boundaryHeight j-height)) z (1,0) ∧
        η/(ρ j)≤fderiv ℝ (F.height j) (T z) (r⁻¹ • T z)) ∧
      ((z=z₀ ∧ 0<H) ∨ (z=(0,x.2) ∧ H=0 ∧ fderiv ℝ a x≠0 ∧ 0<height-a x)) := by
  have hNZ : fderiv ℝ g x≠0 := by
    rw [(hLim.has_derivative x hx.1).fderiv]
    intro hn
    rw [hn,norm_zero] at hN
    norm_num at hN
  obtain ⟨z,hz,hs,hSlope,hAlt⟩ :=
    actual_native_bishop_same_Cayley_nonzero_strict_left_jet_forces_some_seam_outward_gap
      F hr hα hX hJ₀ hJ₂ hJ b ρ hρ hρ₀ height anchor p q hChart z₀ hz₀ γ C N hC hCQ σ g D hLim hCore x hx hNZ
  refine ⟨z,hz,hs,hSlope,?_⟩
  exact hAlt.elim (fun h=>Or.inl ⟨h.1,h.2.1⟩) (fun h=>Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)

#print axioms actual_same_bishop_native_window_saved_left_jet_to_some_real_seam_raw
end CannasHarness.Smooth.Ch11HoferNativeBoundary
