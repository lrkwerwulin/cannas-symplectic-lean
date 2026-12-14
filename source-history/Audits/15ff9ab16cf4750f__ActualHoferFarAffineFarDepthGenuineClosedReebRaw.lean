import CannasHarness.Chapter11HoferNativeBishopActualFarDepthOrbit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1230000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace ActualHoferFarDepthRealReeb
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferHalfStrip Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial E]
  [T2Space M] [CompactSpace M]
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem original_far_depth_real_periodic_integral_curve_and_actual_action
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hImm : ∀ p,Injective (mfderiv IE IV j p))
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    ∃ (τ : ℕ→ℕ) (g : P→Y) (v : P→M) (L : ℝ) (γ : ℝ→M),
      StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧ (g 0).1=0 ∧
      ContDiff ℝ ∞ g ∧ ContMDiff IP (ModelWithCorners.prod 𝓘(ℝ,ℝ) IE) ∞ (fun z=>((g z).1,v z)) ∧
      (∀ z,CylindricalCRAt α X (J (v z)) v (fun y=>(g y).1) z) ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧
      actualOpenDomainHoferEnergy α v (fun z=>(g z).1) univ<(∞:ℝ≥0∞) ∧ 0<L ∧
      Tendsto (nativeHalfSliceAction α (v∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) γ X.atPoint ∧ (∀ t,γ (t+L)=γ t) ∧ (∃ t,γ t≠γ 0) := by
  obtain ⟨τ,g,v,hτ,hOrig,hZero,_,hs,hD,hE,L,γ,hL,hAction,hCurve,hP,hNC⟩ :=
    actual_native_bishop_far_depth_selected_rows_yield_closed_Reeb_orbit Bishop hr j hj hEmb hImm S
      σ hσ hFar hα hX hJ hJJ hJs hPos hV hι hK hKV
  exact ⟨τ,g,v,L,γ,hτ,hOrig,hZero,hs.observed_smooth,hs.native_smooth,
    hs.original_C1.signed_native_CR,hD,hE,hL,hAction,hCurve,hP,hNC⟩

#print axioms original_far_depth_real_periodic_integral_curve_and_actual_action
end ActualHoferFarDepthRealReeb
