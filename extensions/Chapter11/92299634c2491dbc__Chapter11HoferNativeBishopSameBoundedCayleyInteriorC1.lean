import CannasHarness.Chapter11HoferNativeBishopPositiveDepthActualMovingInterior
import CannasHarness.Chapter11HoferNativeBishopFullWindowObservedJetUniform

/-! Choose the genuine small-coefficient radius for the very same
actual target chart, not an arbitrary supplied coefficient tolerance.
This is first-jet convergence on true strict-left interior windows only. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_same_left_elliptic_window_frozen_threshold
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (x : P) (hx : x∈nativeHoferCROpenLeft) :
    ∃ W : NativeBishopActualProjectedC0Window (E:=E) j L.halfProjection L.halfHeight
      (fun _=>nativeHoferCROpenLeft) L.clampedHalfObservation x,
      let η := nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E))
        (nativeBishopActualChartCylindricalJ α X J W.chart 0)
      Nonempty (NativeBishopActualSmallSignedCRWindow W α X J η) ∧
      closedBall x W.radius⊆nativeHoferCROpenLeft ∧
      ∀ z∈nativeBishopClosedCayleyLeft,W.v z=L.v (nativeBishopCayleyHalfScale z) := by
  obtain ⟨W,hWU,hWV⟩ := L.true_interior_projected_chart hj hEmb hInj x hx
  let B₀ := Module.finBasis ℝ (ℝ×E)
  let K₀ := nativeBishopActualChartCylindricalJ α X J W.chart 0
  let η := nativeBishopCRFrozenEpsilon B₀ K₀
  have hη : 0<η := (native_bishop_frozen_CR_perturbation_threshold B₀ K₀).1
  have hg : Continuous L.clampedHalfObservation :=
    L.observed_limit_Lipschitz.continuous.comp
      (nativeBishopCayleyHalfScale.continuous.comp native_bishop_closed_cayley_retract_lipschitz.continuous)
  have hW := actual_native_bishop_same_affine_uniform_small_signed_window W hg α hα X hX J hJ hJJ
    (hJs (W.v x)) (fun n=>⟨native_hofer_CR_open_left_isOpen,L.true_half_rows_smooth_signed_CR hr hX hJJ n⟩)
    (fun n z hz=>L.true_half_observed_derivative_cap hr hj n z hz) η hη
  exact ⟨W,hW,hWU,hWV⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] in
theorem half_observation_eq_g_on_true_left
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    {z : P} (hz : z∈nativeBishopClosedCayleyLeft) :
    L.clampedHalfObservation z=L.g (nativeBishopCayleyHalfScale z) := by
  change L.g (nativeBishopCayleyHalfScale (nativeBishopClosedCayleyRetract z))=_
  rw [native_bishop_closed_cayley_retract_eq hz]

theorem actual_same_strict_left_half_local_C1_operator
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (x : P) (hx : x∈nativeHoferCROpenLeft) :
    ∃ γ>0,closedBall x γ⊆nativeHoferCROpenLeft ∧
      ContDiffOn ℝ 1 L.clampedHalfObservation (ball x γ) ∧
      ContMDiffOn IP IC 1 (fun z=>((L.clampedHalfObservation z).1,L.v (nativeBishopCayleyHalfScale z)))
        (ball x γ) ∧
      ∀ b<γ,TendstoUniformlyOn
        (fun n=>fderiv ℝ (fun z=>(L.halfHeight n z,j (L.halfProjection n z))))
        (fderiv ℝ L.clampedHalfObservation) atTop (closedBall x b) := by
  obtain ⟨W,⟨B⟩,hWU,hWV⟩ := L.actual_same_left_elliptic_window_frozen_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs x hx
  let γ := B.domainRadius/32
  have hγ : 0<γ := div_pos B.domain_pos (by norm_num)
  have hγW : γ≤W.radius := (show γ≤B.domainRadius by dsimp [γ]; linarith [B.domain_pos]).trans B.domain_inside.le
  have hLeft : closedBall x γ⊆nativeHoferCROpenLeft := (closedBall_subset_closedBall hγW).trans hWU
  obtain ⟨hC1,hN,hD⟩ := B.same_full_window_c1_and_observed_derivatives hj le_rfl
  refine ⟨γ,hγ,hLeft,hC1,hN.congr ?_,hD⟩
  intro z hz
  have hzL : z∈nativeBishopClosedCayleyLeft := (show z.1<0 from hLeft (ball_subset_closedBall hz)).le
  exact congrArg (fun p=>( (L.clampedHalfObservation z).1,p)) (hWV z hzL).symm

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_same_left_elliptic_window_frozen_threshold
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_same_strict_left_half_local_C1_operator
end CannasHarness.Smooth.Ch11HoferNativeBubble

