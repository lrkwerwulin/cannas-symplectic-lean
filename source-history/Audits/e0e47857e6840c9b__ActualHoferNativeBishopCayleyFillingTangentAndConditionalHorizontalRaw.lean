import CannasHarness.Chapter11HoferNativeBishopSameCayleySeamFillingHorizontal

/-! Exact filling path and actual pulled dα on the original ordered
axes. No positive original horizontal integral without the two
separate verified hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleyFillingTangentAndConditionalHorizontalRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_real_seam_filling_tangent_and_only_conditionally_positive_contact_area
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) s t)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧ ContinuousOn B Q.source)
    (hSlice : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ x : P,(x,0)∈Q.source→p+x∈V₀ ∧ Q (x,0)=(height,ι (p+x)))
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W) (N : NNReal)
    (hC : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hReal : ∀ z∈closedBall p₁ ε₁∪closedBall p₂ ε₂,z.1=0→(g z).2=0)
    (hLeft : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩{w : P|w.1<0},
      fderiv ℝ g z (0,1)=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z (1,0))) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let V := ball p₁ ε₁∪ball p₂ ε₂
    let u := fun z=>(Q (g z)).2
    let k := fun z=>p+(g z).1
    let H := fun w=>Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) w (1,0) (0,1)
    ∀ z∈V,z.1=0→
      Q (g z)=(height,ι (k z)) ∧
      mfderiv IP IE u z (0,1)=mfderiv IP IE ι (k z) (fderiv ℝ k z (0,1)) ∧
      (∃ v : P,mfderiv IP IE ι (k z) v=mfderiv IP IE u z (0,1)) ∧
      (fderiv ℝ g z≠0→(∀ v : P,mfderiv IP IE ι (k z) v≠(show E from R.atPoint (u z)))→
        mfderiv IP IE u z (1,0)≠0 ∧ 0<H z ∧
        ∀ δ>0,let A := (V∩{w : P|w.1<0})∩ball z δ
          (∀ w∈A,0≤H w) ∧ (∃ w∈A,0<H w) ∧ 0<∫⁻ w in A,ENNReal.ofReal (H w) ∂volume) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  have H := actual_native_bishop_same_Cayley_seam_filling_tangent_and_conditional_horizontal_area
    F hα hR hJ₀ hJ hV₀ hι b ρ height anchor p q hChart hSlice p₁ p₂ ε₁ ε₂ C N hC σ g D hLim hReal hLeft
  dsimp only
  intro z hz hzero
  obtain ⟨_,hVal,hJet,hTan,hArea⟩ := H z hz hzero
  refine ⟨hVal,hJet,hTan,?_⟩
  intro hNZ hTrans
  apply hArea hNZ
  rintro ⟨v,hv⟩
  exact hTrans v hv

#print axioms actual_same_real_seam_filling_tangent_and_only_conditionally_positive_contact_area
end ActualHoferNativeBishopCayleyFillingTangentAndConditionalHorizontalRaw
