import CannasHarness.Chapter11HoferNativeBishopActualSameSeamFillingParameter
import CannasHarness.Chapter11HoferNativeBishopActualObservedSeamFillingJetBound
import CannasHarness.Chapter11HoferNativeBishopCayleyPrechartHeightGapRegularity
import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginWindow

/-! The true characteristic-singular compact filling parameter makes
the literal original normal height slope decay. This is a prelimit
boundary statement on actual original disks, not a derivative
assumption or a reflected chart at the singular limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_singular_filling_origin_original_prechart_normal_height_decay
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    (hι : ContMDiffOn IP IE ∞ ι O) (hFill : InjOn ι K)
    (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hSing : ∀ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)=0) :
    let f := fun n=>L.trueOriginCayleyFilling n 0
    let a := fun n z=>(L.trueOriginCayleyRows n z).1
    (∀ n,f n∈K) ∧ Tendsto f atTop (𝓝[K] c) ∧
    Tendsto (fun n=>nativeCharacteristicColumnMax α ι (f n)) atTop (𝓝 0) ∧
    (∃ C>0,∀ n,‖fderiv ℝ (L.trueOriginCayleyFilling n) (0:P) domainT‖≤C) ∧
    Tendsto (fun n=>fderiv ℝ (a n) (0:P) domainS) atTop (𝓝 0) := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  let f := nativeHoferBishopCayleyFillingSeed G b ρ (0:P)
  let a := nativeHoferBishopCayleyFixedHeight G b ρ A
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  obtain ⟨hF,c',_hc',_hEc',hUnique,hF'⟩ := L.actual_same_selected_fixed_seam_filling_parameter_tendsto
    hr hK (hι.continuousOn.mono hKO) hFill (0:P) rfl
  have hcEq : c=c' := hUnique c hc hEc
  rw [←hcEq] at hF'
  have hLim : Tendsto f atTop (𝓝[K] c) := hF'
  obtain ⟨C,hC,hCap⟩ := actual_native_bishop_all_selected_cayley_seam_filling_tangent_cap
    F hr j hj S hO hK hKO hι hImm (fun p _=>hInj (ι p))
  have hB (n : ℕ) : ‖fderiv ℝ (fun z=>nativeHoferBishopCayleyFillingSeed G b ρ z n) (0:P) domainT‖≤C :=
    (hCap (k n) 0).2.2
  have hNN : Tendsto (fun n=>nativeCharacteristicColumnMax α ι (f n)) atTop (𝓝 0) :=
    actual_native_bishop_Cayley_singular_seed_limit_columns_decay G hα b ρ (0:P) id c hO hι hKO hc hLim hSing
  have hD : Tendsto (fun n=>fderiv ℝ (a n) (0:P) domainS) atTop (𝓝 0) :=
    actual_native_bishop_Cayley_singular_seed_limit_prechart_normal_height_decay G hr hα hX hJJ b ρ hρ
      (0:P) rfl A id c hO hι hKO hc hLim hSing C (Eventually.of_forall hB)
  exact ⟨hF,hLim,hNN,⟨C,hC,hB⟩,hD⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_singular_filling_origin_original_prechart_normal_height_decay
end CannasHarness.Smooth.Ch11HoferNativeBubble
