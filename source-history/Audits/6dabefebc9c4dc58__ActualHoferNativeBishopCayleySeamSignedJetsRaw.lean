import CannasHarness.Chapter11HoferNativeBishopSameCayleyOriginalSeamCR

/-! The exact native limit and its ordered literal real-coordinate
derivatives on the actually covered seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleySeamSignedJetsRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_Bishop_seam_has_literal_signed_native_first_jets
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hR : IsReebVectorField α R) (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    {V₀ : Set P} (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContinuousOn B Q.source)
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W) (N : NNReal)
    (hC : IsCompact C) (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let V := ball p₁ ε₁∪ball p₂ ε₂
      ∀ n z,z∈V∩{w : P|w.1<0}→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (hLeft : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩{w : P|w.1<0},
      fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z (1,0))) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let u := fun z=>(Q (g z)).2
    let a := fun z=>(Q (g z)).1
    ∀ z∈ball p₁ ε₁∪ball p₂ ε₂,z.1=0→
      (∃ k∈K,Q (g z)=(height,ι k)) ∧
      fderiv ℝ a z (0,1) = -Form.eval₁ α (u z) (mfderiv IP IE u z (1,0)) ∧
      fderiv ℝ a z (0,1)=0 ∧ Form.eval₁ α (u z) (mfderiv IP IE u z (1,0))=0 ∧
      fderiv ℝ a z (1,0)=Form.eval₁ α (u z) (mfderiv IP IE u z (0,1)) ∧
      mfderiv IP IE u z (0,1)=
        (fderiv ℝ a z (1,0)) • (show E from R.atPoint (u z))+J (u z) (mfderiv IP IE u z (1,0)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  have h := actual_native_bishop_same_Cayley_limit_seam_CR_normal_contact_jet_zero F hr hR hJ₀ hι hK hKV
    b ρ height hρ anchor p q hChart p₁ p₂ ε₁ ε₂ C N hC hCQ σ g D hLim hCore hLeft
  dsimp only
  intro z hz hzero
  obtain ⟨ha,⟨k,hk,hu⟩,hCR,ht,hs,hst,hT⟩ := h z hz hzero
  exact ⟨⟨k,hk,Prod.ext ha hu.symm⟩,hCR.real_t,ht,hs,hst,hT⟩

#print axioms actual_same_Bishop_seam_has_literal_signed_native_first_jets
end ActualHoferNativeBishopCayleySeamSignedJetsRaw
