import CannasHarness.Chapter11HoferNativeMovingArcFullThreshold
import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthShrinkingArcContactAction

/-! The actual positive-depth local reflected sequence already providing
the original shrinking arcs gives a true horizontal area lower bound on
the original moving balls at exactly the selected scale. There is no new
selection and no replacement of the native geometry or original cap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_original_selected_scale_preserves_full_arc_threshold
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let C := nativeFixedCharacteristicContactArea α ι K
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let ρ := fun n=>S.scale (m n)
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      StrictMono (fun n=>m n+S.tail) ∧ (∀ n,0<ρ n ∧ e n 0∈nativeRoundBoundary r) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n+S.tail)) (e n) ε)
        atTop (𝓝 c₀) ∧ 0<c₀ ∧ 2*ε*η≤c₀ ∧
      ∀ q<c₀,
        let d := 1+32*ε*c₀/(c₀-q)
        let ℓ := max 2 (24*(C+1)/(c₀-q))
        0<d ∧ 2≤ℓ ∧ Tendsto (fun n=>ℓ*(d*ρ n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,q<∫ x in ball (e n 0) (ℓ*(d*ρ n))∩nativeHoferRoundDisk r,
          nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n+S.tail)) x := by
  obtain ⟨R,hR,n₀,ψ,g,_Dg,ε,hε,hεR,η,hη,_hNative,hMono,hSame,hScale,hArc,hAction,hLo,_⟩ :=
    B.actual_same_positive_depth_shrinking_original_seam_arcs_positive_contact_action
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  let C := nativeFixedCharacteristicContactArea α ι K
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let ρ := fun n=>S.scale (m n)
  let a := fun z=>(B.originChart (g z)).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hc₀ : 0<c₀ := (show 0<2*ε*η by positivity).trans_le hLo
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (m n)
  refine ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,
    fun n=>⟨hρ n,(hArc n).2.1 (mem_univ 0)⟩,hScale,hSame,hAction,hc₀,hLo,?_⟩
  intro q hq
  let d := 1+32*ε*c₀/(c₀-q)
  let ℓ := max 2 (24*(C+1)/(c₀-q))
  obtain ⟨hD,hL,hW⟩ := actual_native_bishop_selected_scale_horizontal_area_exceeds_arc_threshold
    F hr hα hX hJJ hPos hO hι hK hKO (fun n=>m n+S.tail)
    (fun n=>S.center (m n)) ρ hρ hε.le hc₀ hAction q hq
  have hSmall : Tendsto (fun n=>ℓ*(d*ρ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x:=ℓ)).mul ((tendsto_const_nhds (x:=d)).mul hScale)
  exact ⟨hD,hL,hSmall,hW⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_original_selected_scale_preserves_full_arc_threshold
end CannasHarness.Smooth.Ch11HoferNativeBubble

