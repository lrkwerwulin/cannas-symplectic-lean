import CannasHarness.Chapter11HoferNativeBishopGivenFarC0WholePlaneC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1160000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace ActualHoferFarAffineWholePlaneC2
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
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

theorem original_given_diagonal_actual_whole_plane_native_and_observed_C2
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
    ∃ v : P→M,
      (∀ z,j (v z)=(g z).2) ∧ ContDiff ℝ 2 g ∧
      ContMDiff IP (ModelWithCorners.prod 𝓘(ℝ,ℝ) IE) 2 (fun z=>((g z).1,v z)) ∧
      (∀ z,CylindricalCRAt α X (J (v z)) v (fun y=>(g y).1) z) ∧
      (∀ K' : Set P,IsCompact K'→
        TendstoUniformlyOn (fun n z=>(a n z,j (u n z))) g atTop K') ∧
      (∀ K' : Set P,IsCompact K'→∀ᶠ n in atTop,K'⊆U n) ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ := by
  intro u a U
  obtain ⟨v,h,hLower⟩ := actual_native_bishop_upgrade_given_far_C0_diagonal_whole_plane_C2
    Bishop hr j hj hInj S κ g hg hC0 hW hα hX hJ hJJ hJs hPos hV hι hK hKV
  exact ⟨v,h.original_C1.actual_observation,h.observed_C2,h.native_C2,
    h.original_C1.signed_native_CR,h.original_C1.observed_values_compact,
    h.original_C1.original_domains_compact,hLower⟩

#print axioms original_given_diagonal_actual_whole_plane_native_and_observed_C2
end ActualHoferFarAffineWholePlaneC2
