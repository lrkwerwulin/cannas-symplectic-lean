import CannasHarness.Chapter11HoferNativeBishopSameCayleyNonzeroSeamDichotomy

/-! Independent concrete axes and original disk variables.
A surviving jet at a moving interior maximum is not an input here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 29000000
set_option synthInstance.maxHeartbeats 1900000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory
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

theorem actual_same_Bishop_nonzero_seam_axes_positive_concrete_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r i K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ x v,Form.eval₁ α x v=0→Form.eval₁ α x (J x v)=0)
    (hJ : ∀ x v,Form.eval₁ α x v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) x v (J x v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor i height p)
      (nativeHoferChartAdaptedMatrix α X J anchor i height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (z₀ : P) (hz₀ : z₀.1=0) (γ : ℝ) (hγ : 0<γ) (C : Set W) (N : NNReal) (hC : IsCompact C)
    (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→(P→L[ℝ]W))
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      NativeHoferCRFixedWindowC1Limit z₀ γ C N
        (fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ n))
        σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball z₀ γ∩{w : P|w.1<0}→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (hEq : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ∀ z∈ball z₀ γ∩{w : P|w.1<0},
      fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z (1,0)))
    (hNZ : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ¬(fderiv ℝ (fun x=>(Q (g x)).1) z₀=0 ∧ mfderiv IP IE (fun x=>(Q (g x)).2) z₀=0)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let a := fun x=>(Q (g x)).1
    let u := fun x=>(Q (g x)).2
    0<fderiv ℝ a z₀ (1,0) ∧
    (∃ η>0,∀ᶠ j in atTop,
      let m := σ j
      let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
      η≤fderiv ℝ (fun z=>F.height m (T z)-(F.boundaryHeight m-height)) z₀ (1,0) ∧
        η/(ρ m)≤fderiv ℝ (F.height m) (T z₀) (r⁻¹ • T z₀)) ∧
    ((∃ x∈ball z₀ γ∩{w : P|w.1<0},
        0<Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x (1,0) (0,1)) ∨
      (mfderiv IP IE u z₀ (1,0)=0 ∧
        mfderiv IP IE u z₀ (0,1)=(fderiv ℝ a z₀ (1,0)) • (show E from X.atPoint (u z₀)))) := by
  obtain ⟨hpos,hGap,h⟩ :=
    actual_native_bishop_same_Cayley_nonzero_fixed_seam_jet_forces_signed_outward_gap F hr hα hX hJ₀ hJ
      b ρ hρ hρ₀ height anchor p q hChart z₀ hz₀ γ hγ C N hC hCQ σ g D hLim hCore hEq hNZ
  refine ⟨hpos,hGap,?_⟩
  exact h.elim (fun hp=>Or.inl hp.2.2.1) (fun hq=>Or.inr ⟨hq.1,hq.2.2⟩)

#print axioms actual_same_Bishop_nonzero_seam_axes_positive_concrete_raw
end CannasHarness.Smooth.Ch11HoferNativeBoundary
