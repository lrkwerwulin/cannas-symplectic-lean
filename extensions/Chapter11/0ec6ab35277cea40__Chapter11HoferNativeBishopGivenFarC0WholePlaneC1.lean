import CannasHarness.Chapter11HoferNativeBishopGlobalSameObserverCompactJets
import CannasHarness.Chapter11HoferNativeBishopSameOriginalFarSignedSupplier

/-! Upgrade the given genuine far-affine C0 diagonal and its
specified observed limit. The true original signed row structure
supplies the actual small windows, and no new global extraction
of original rows is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1160000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_upgrade_given_far_C0_diagonal_whole_plane_C1
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (hg : Continuous g)
    (hC0 : TendstoLocallyUniformly (fun n=>nativeBishopAffineObserved j
      (Bishop.projection (κ n+S.tail)) (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))) g atTop)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    ∃ v : P→M,NativeBishopActualWholePlaneC1 j u a U g v α X J ∧ (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ := by
  classical
  intro u a U
  let W := fun x=>Classical.choice (hW x)
  let η := fun x=>nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
    (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)
  have hη (x : P) : 0<η x :=
    (native_bishop_frozen_CR_perturbation_threshold (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)).1
  let B : ∀ x,NativeBishopActualSmallSignedCRWindow (W x) α X J (η x) :=
    fun x=>Classical.choice (actual_native_bishop_same_original_affine_chart_small_signed_window
      Bishop hr j hj S κ g hg x (W x) hα hX hJ hJJ (hJs ((W x).v x)) hPos hV hι hK hKV (η x) (hη x)).1
  obtain ⟨v,h⟩ := native_bishop_same_sequence_whole_plane_C1_from_actual_windows j hj hInj
    u a U g hC0 α X hX J hJ W η B (fun _=>le_rfl)
  have ho := (h.observed_operators_compact ({0}:Set P) isCompact_singleton).tendsto_at (mem_singleton (0:P))
  have hLower : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ :=
    isClosed_Ici.mem_of_tendsto (continuous_norm.continuousAt.tendsto.comp ho)
      (Eventually.of_forall (fun n=>(actual_native_bishop_same_far_affine_observed_estimate Bishop j hj S (κ n)).2.1))
  exact ⟨v,h,hLower⟩

#print axioms actual_native_bishop_upgrade_given_far_C0_diagonal_whole_plane_C1
end CannasHarness.Smooth.Ch11HoferNativeBubble
