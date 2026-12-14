import CannasHarness.Chapter11HoferNativeBishopActualSameSeamFillingParameter
import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthActualOriginOutward
import CannasHarness.Chapter11HoferNativeBishopActualObservedSeamFillingJetBound
import CannasHarness.Chapter11HoferNativeBishopCayleyPrechartHeightGapRegularity

/-! At the exact original origin seam of the positive-depth branch,
the original normal slope and the genuine tangential parameter cap
rule out characteristic singularity. The fixed diagonal already
converges in the original compact parameter disk. No limit boundary
differentiability or boundary chart is presupposed or asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_same_positive_depth_origin_has_regular_filling_parameter
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d)
    {Q : Set P} (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K⊆Q)
    (hι : ContMDiffOn IP IE ∞ ι Q)
    (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p)) :
    let k := fun n=>σ (L.τ n)
    let G := F.reindex (fun n=>k n+S.tail)
    let b := S.center∘k
    let ρ := S.scale∘k
    let f := nativeHoferBishopCayleyFillingSeed G b ρ (0:P)
    ∃ c∈K,ι c=L.v (0:P) ∧ Tendsto f atTop (𝓝[K] c) ∧
      c∈nativeCharacteristicRegularPatch α ι Q ∧
      ∃ η>0,∃ C>0,
        η/(2*C)≤nativeCharacteristicColumnMax α ι c ∧
        (∀ n,‖fderiv ℝ (fun z=>nativeHoferBishopCayleyFillingSeed G b ρ z n) (0:P) domainT‖≤C) ∧
        ∀ᶠ n in atTop,
          f n∈nativeCharacteristicRegularPatch α ι Q ∧
          η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight G b ρ A n) (0:P) domainS := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  let f := nativeHoferBishopCayleyFillingSeed G b ρ (0:P)
  let a := nativeHoferBishopCayleyFixedHeight G b ρ A
  let w := fun n=>fderiv ℝ (fun z=>nativeHoferBishopCayleyFillingSeed G b ρ z n) (0:P) domainT
  have hρ : ∀ n,0<ρ n := fun n=>S.scale_pos (k n)
  obtain ⟨hF,c,hc,hEc,_,hLim⟩ := L.actual_same_selected_fixed_seam_filling_parameter_tendsto
    hr hK (hι.continuousOn.mono hKQ) hFill (0:P) rfl
  obtain ⟨_,_,_,η,hη,hD⟩ := L.actual_bounded_Cayley_same_positive_depth_original_gap_and_seam_outward
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  obtain ⟨C,hC,hTC⟩ := actual_native_bishop_all_selected_cayley_seam_filling_tangent_cap
    F hr j hj S hQ hK hKQ hι hImm (fun p _=>hInj (ι p))
  have hCap (n : ℕ) : ‖w n‖≤C := (hTC (k n) 0).2.2
  have hSlope : ∀ᶠ n in atTop,η≤fderiv ℝ (a n) (0:P) domainS :=
    hD.mono (fun _ hn=>hn.2.2.1)
  have hHeight : ∀ᶠ n in atTop,‖w n‖≤C ∧ η≤|fderiv ℝ (a n) (0:P) domainS| :=
    hSlope.mono (fun n hn=>⟨hCap n,hn.trans (le_abs_self _)⟩)
  obtain ⟨hCol,hReg⟩ := actual_native_bishop_Cayley_regular_seed_from_prechart_normal_height_gap
    G hr hα hX hJJ b ρ hρ (0:P) rfl A id c hQ hι hKQ hc hLim η C hη hC hHeight
  refine ⟨c,hc,hEc,hLim,hReg,η,hη,C,hC,hCol,hCap,?_⟩
  filter_upwards [hSlope] with n hn
  have hEq : fderiv ℝ (a n) (0:P) domainS=
      Form.eval₁ α (ι (f n)) (mfderiv IP IE ι (f n) (w n)) :=
    (actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
      G hr hα hX hJJ b ρ hρ A n (0:P) rfl hQ hι hKQ).2
  have hNZ : Form.eval₁ α (ι (f n)) (mfderiv IP IE ι (f n) (w n))≠0 :=
    ne_of_gt (hEq ▸ hη.trans_le hn)
  exact ⟨⟨hKQ (hF n),w n,hNZ⟩,hn⟩

end NativeBishopActualBoundedDepthCayleyC0
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_same_positive_depth_origin_has_regular_filling_parameter
end CannasHarness.Smooth.Ch11HoferNativeBubble
