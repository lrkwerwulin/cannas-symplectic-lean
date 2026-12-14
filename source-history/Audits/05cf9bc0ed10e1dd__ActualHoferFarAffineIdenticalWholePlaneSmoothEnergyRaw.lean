import CannasHarness.Chapter11HoferNativeBishopFarNativeSmoothFiniteEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1240000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace ActualHoferFarAffineNativeSmoothEnergy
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

theorem same_literal_original_smooth_plane_and_finite_native_energies
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (hg : Continuous g) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hLower : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let Eₛ := actualOpenDomainHoferEnergy α v b univ
    let Eᵢ := nativeSymplectizationHoferEnergy α v b univ
    let Eₙ := nativeEndNormalizedFirstOrderHoferEnergy α v b univ
    let L := liminf (fun n=>actualOpenDomainHoferEnergy α (u n) (a n) (U n)) atTop
    ContDiff ℝ ∞ g ∧
      ContMDiff IP (ModelWithCorners.prod 𝓘(ℝ,ℝ) IE) ∞ (fun z=>(b z,v z)) ∧
      (∀ z,CylindricalCRAt α X (J (v z)) v b z) ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧ (∃ z : P,(b z,v z)≠(b 0,v 0)) ∧
      Eᵢ=Eₛ ∧ Eₛ=Eₙ ∧ Eₛ≤L ∧ L≤cap ∧ cap<(∞:ℝ≥0∞) := by
  intro _ _ _ b cap Eₛ Eᵢ Eₙ L
  obtain ⟨h,d,g₀,e₁,e₂,e₃,e₄,e₅⟩ :=
    actual_native_bishop_same_fixed_far_C1_lift_smooth_finite_energy Bishop hr j hj hInj S κ
      g hg v hW hWhole hLower hα hX hJ hJJ hJs hPos hV hι hK hKV
  exact ⟨h.observed_smooth,h.native_smooth,h.original_C1.signed_native_CR,d,g₀,e₁,e₂,e₃,e₄,e₅⟩

#print axioms same_literal_original_smooth_plane_and_finite_native_energies
end ActualHoferFarAffineNativeSmoothEnergy
