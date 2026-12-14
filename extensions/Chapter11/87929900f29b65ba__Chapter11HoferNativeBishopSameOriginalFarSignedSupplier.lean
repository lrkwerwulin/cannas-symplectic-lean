import CannasHarness.Chapter11HoferNativeBishopSameAffineSmallSignedWindow

/-! Feed the real shrinking affine disk maps directly into the
same fixed projected chart. The exact original signed energy is
retained on the same indices but is not passed to the C0 limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 925000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_original_affine_chart_small_signed_window
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (κ : ℕ→ℕ) (g : P→ℝ×V) (hg : Continuous g) (x : P)
    (W : NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (F.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (F.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJs : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J (W.v x)) (extChartAt IE (W.v x)).target)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀)
    (η : ℝ) (hη : 0<η) :
    Nonempty (NativeBishopActualSmallSignedCRWindow W α X J η) ∧
      ∀ n,let k := κ n+S.tail
          let b := S.center (κ n)
          let ρ := S.scale (κ n)
          let U := nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r
          let u := nativeBubbleProjection (F.projection k) b ρ
          let a := nativeBubbleCenteredHeight (F.height k) b ρ
          actualOpenDomainHoferEnergy α u a U=
            ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection k) r) := by
  have hAll n := actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    F hr S (κ n) hα hX hPos hV hι hK hKV
  refine ⟨?_,fun n=>(hAll n).2.2.2.2.1⟩
  exact actual_native_bishop_same_affine_uniform_small_signed_window W hg α hα X hX J hJ hJJ hJs
    (fun n=>⟨(hAll n).1,(hAll n).2.1,(hAll n).2.2.1,(hAll n).2.2.2.1⟩)
    (fun n q hq=>(actual_native_bishop_same_far_affine_observed_estimate F j hj S (κ n)).2.2 q hq)
    η hη

#print axioms actual_native_bishop_same_original_affine_chart_small_signed_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
