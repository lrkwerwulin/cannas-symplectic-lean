import CannasHarness.Chapter11HoferNativeBishopWholePlaneTrueCutoffFatou
import CannasHarness.Chapter11HoferNativeBishopFarAffineOriginalEnergy

/-! Original observed-normalized far-affine rows, same given
whole-plane C1 limit, and each fixed genuine signed cutoff.
The original smooth prelimit uniform area budget is transported
without redefining the C1 limit's whole Hofer energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1160000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_given_far_whole_plane_C1_each_original_cutoff_bounded
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    cap<(∞:ℝ≥0∞) ∧ NativeBubbleFirstJets (E:=E) u a v b ∧
    ∀ c : AdmissibleHoferCutoff,
      let d := nativeBubbleCutoffJet α v b c
      let D := fun n z=>actualHoferDensity α (u n) (a n) c.toFun z
      (∀ z,0≤d z ∧ Tendsto (fun n=>(U n).indicator (fun y=>ENNReal.ofReal (D n y)) z)
        atTop (𝓝 (ENNReal.ofReal (d z)))) ∧
      (∫⁻ z,ENNReal.ofReal (d z) ∂volume)≤
        liminf (fun n=>∫⁻ z in U n,ENNReal.ofReal (D n z) ∂volume) atTop ∧
      (∫⁻ z,ENNReal.ofReal (d z) ∂volume)≤cap := by
  intro u a U b cap
  have hAll (n : ℕ) := actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    Bishop hr S (κ n) hα hX hPos hV hι hK hKV
  have hU : ∀ n,IsOpen (U n) := fun n=>(hAll n).1
  have hUj : ∀ n,ContMDiffOn IP IE ∞ (u n) (U n) := fun n=>(hAll n).2.1
  have hAj : ∀ n,ContDiffOn ℝ ∞ (a n) (U n) := fun n=>(hAll n).2.2.1
  have hBound : ∀ n,actualOpenDomainHoferEnergy α (u n) (a n) (U n)≤cap :=
    fun n=>(hAll n).2.2.2.2.2.1
  have hJ := native_bishop_full_observation_gives_actual_native_first_jets hInj hWhole hW 4
    (fun n z hz=>(actual_native_bishop_same_far_affine_observed_estimate Bishop j hj S (κ n)).2.2 z hz)
  have hEx (z : P) : ∀ᶠ n in atTop,z∈U n :=
    (hWhole.original_domains_compact ({z}:Set P) isCompact_singleton).mono (fun n hn=>hn (mem_singleton z))
  refine ⟨ENNReal.ofReal_lt_top,hJ,?_⟩
  intro c d D
  have hFatou := native_bishop_C1_true_original_cutoff_fatou α hα hU hEx hUj hAj hJ c
  refine ⟨?_,hFatou.2,native_bishop_C1_true_original_cutoff_bound α hα hU hEx hUj hAj hJ cap hBound c⟩
  intro z
  exact ⟨native_bishop_C1_original_cutoff_jet_nonnegative α X hX J hPos v b c z (hWhole.signed_native_CR z),hFatou.1 z⟩

#print axioms actual_native_bishop_given_far_whole_plane_C1_each_original_cutoff_bounded
end CannasHarness.Smooth.Ch11HoferNativeBubble
