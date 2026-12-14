import CannasHarness.Chapter11HoferNativeBishopSameOriginalFarOriginSurvives

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Metric Manifold Function Topology
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
  Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ

theorem actual_audit_far_affine_original_origin_half_norm_and_nonconstant
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    {r : ℝ} {ι : P→M} {K : Set P}
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (hκ : StrictMono κ) {g : P→ℝ×V}
    (W : NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g (0:P))
    {η : ℝ} (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E))
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let Ψ : ℝ×E→ℝ×V := fun y=>((W.chart.symm y).1,j (W.chart.symm y).2)
    let γ := B.domainRadius/32
    let v := fun z=>W.chart ((g z).1,W.v z)
    ∃ (φ : ℕ→ℕ) (D : P→P→L[ℝ](ℝ×E)),
      StrictMono (κ∘φ) ∧ ContDiffOn ℝ 1 v (ball (0:P) γ) ∧
      HasFDerivAt g ((fderiv ℝ Ψ (0:ℝ×E)).comp (D 0)) (0:P) ∧
      Tendsto (fun n=>fderiv ℝ (nativeBishopAffineObserved j (Bishop.projection (κ (φ n)+S.tail))
        (Bishop.height (κ (φ n)+S.tail)) (S.center (κ (φ n))) (S.scale (κ (φ n)))) (0:P))
        atTop (𝓝 (fderiv ℝ g (0:P))) ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧ fderiv ℝ v (0:P)≠0 ∧
      ∃ z∈ball (0:P) γ,g z≠g 0 ∧ ((g z).1,W.v z)≠((g 0).1,W.v 0) ∧ v z≠v 0 := by
  intro Ψ γ v
  obtain ⟨φ,D,hφ,h⟩ := actual_native_bishop_original_far_affine_origin_nonconstant Bishop j hj S κ hκ W B hη
  exact ⟨φ,D,hφ,h.local_actual_C1.limit_C1,h.observer_center_derivative,
    h.observer_center_derivatives_tendsto,h.observer_center_lower,h.coordinate_center_nonzero,
    h.genuine_local_separation⟩

#print axioms actual_audit_far_affine_original_origin_half_norm_and_nonconstant
