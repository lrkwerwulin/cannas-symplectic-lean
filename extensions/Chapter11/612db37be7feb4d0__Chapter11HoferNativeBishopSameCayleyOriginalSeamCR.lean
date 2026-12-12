import CannasHarness.Chapter11HoferNativeC1FixedHeightSeamJets

/-! True seam CR and the signed normal-contact jet of the same
actual two-window Bishop Cayley limit, with its original fixed
height and characteristic trace recovered from the same sigma. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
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

theorem actual_native_bishop_same_Cayley_limit_seam_CR_normal_contact_jet_zero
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
      let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let V := ball p₁ ε₁∪ball p₂ ε₂
      ∀ n z,z∈V∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C)
    (hLeft : let B := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈(ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCROpenLeft,
      fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient B g z (fderiv ℝ g z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let u := fun z=>(Q (g z)).2
    let a := fun z=>(Q (g z)).1
    ∀ z∈ball p₁ ε₁∪ball p₂ ε₂,z.1=0→
      a z=height ∧ u z∈ι '' K ∧ CylindricalCRAt α R (J (u z)) u a z ∧
      fderiv ℝ a z domainT=0 ∧ Form.eval₁ α (u z) (mfderiv IP IE u z domainS)=0 ∧
      fderiv ℝ a z domainS=Form.eval₁ α (u z) (mfderiv IP IE u z domainT) ∧
      mfderiv IP IE u z domainT=(fderiv ℝ a z domainS) • (show E from R.atPoint (u z))+J (u z) (mfderiv IP IE u z domainS) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let V := ball p₁ ε₁∪ball p₂ ε₂
  let u := fun z=>(Q (g z)).2
  let a := fun z=>(Q (g z)).1
  have hV : IsOpen V := isOpen_ball.union isOpen_ball
  have hG : MapsTo g V Q.source := fun _ hz=>hCQ (hz.elim
    (fun hy=>hLim.first.values_in_range (ball_subset_closedBall hy))
    (fun hy=>hLim.second.values_in_range (ball_subset_closedBall hy)))
  obtain ⟨_,_,hTr⟩ := actual_native_bishop_same_Cayley_C1_limit_has_native_seam_trace
    F hr b ρ height hρ Q hι hK hKV p₁ p₂ ε₁ ε₂ C N hC hCQ σ g D hLim hCore
  obtain ⟨_,hA,hCR⟩ := actual_native_hofer_same_C1_limit_CR_through_real_seam α R hR J hJ₀
    anchor ι height p q hChart g hV hLim.actual_union_c1 hG hLeft
  dsimp only
  intro z hz hzero
  have hCL : z∈V∩nativeHoferCRClosedLeft := ⟨hz,hzero.le⟩
  have hAd : DifferentiableAt ℝ a z :=
    ((hA z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
  have ht := native_hofer_fixed_actual_seam_height_tangential_derivative_zero a height hV z hz hzero hAd
    (fun w hw hw₀=>(hTr w hw hw₀).1)
  obtain ⟨hS,hST,hT⟩ := native_hofer_real_seam_CR_signed_contact_jet α R (J (u z)) u a z (hCR z hCL) ht
  exact ⟨(hTr z hz hzero).1,(hTr z hz hzero).2,hCR z hCL,ht,hS,hST,hT⟩

#print axioms actual_native_bishop_same_Cayley_limit_seam_CR_normal_contact_jet_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
