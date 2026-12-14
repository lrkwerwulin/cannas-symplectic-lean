import CannasHarness.Chapter11HoferNativeBishopFarSameActualLimitPeriodicReeb
import CannasHarness.Chapter11HoferNativeBishopSameAffineChartWindow

/-! Starting with actual normalized Bishop rows whose original
scaled depths diverge, the previously verified actual extraction
supplies a single genuine diagonal and all true local charts.
Apply the same-limit orbit theorem to exactly that diagonal.
This is the actual far-depth branch of a given family, not
generation of that family or the boundary-depth branch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1230000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferHalfStrip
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

theorem actual_native_bishop_far_depth_selected_rows_yield_closed_Reeb_orbit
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
    ∃ (τ : ℕ→ℕ) (g : P→Y) (v : P→M),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      let u := fun n=>nativeBubbleProjection (Bishop.projection (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n)))
      let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n)))
      let U := fun n=>nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r
      let b := fun z=>(g z).1
      b 0=0 ∧ TendstoLocallyUniformly (fun n z=>(a n z,j (u n z))) g atTop ∧
      NativeBishopActualWholePlaneSmooth j u a U g v α X J ∧ (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧
      actualOpenDomainHoferEnergy α v b univ<(∞:ℝ≥0∞) ∧
      ∃ (L : ℝ) (γ : ℝ→M),0<L ∧ Tendsto (nativeHalfSliceAction α (v∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
        IsMIntegralCurve (I:=IE) γ X.atPoint ∧ Function.Periodic γ L ∧ (∃ t,γ t≠γ 0) := by
  obtain ⟨τ,g,hτ,hRows,hZero,_,hLip,hLoc,hW⟩ :=
    actual_native_bishop_global_C0_same_original_rows_chart_at_every_point Bishop hr j hj hEmb hImm S σ hσ hFar
  obtain ⟨v,h⟩ := actual_native_bishop_given_far_C0_diagonal_positive_action_closed_Reeb_orbit
    Bishop hr j hj hEmb.injective S (σ∘τ) g hLip.continuous hLoc hW hα hX hJ hJJ hJs hPos hV hι hK hKV
  exact ⟨τ,g,v,hτ,hRows,hZero,hLoc,h⟩

#print axioms actual_native_bishop_far_depth_selected_rows_yield_closed_Reeb_orbit
end CannasHarness.Smooth.Ch11HoferNativeBubble
