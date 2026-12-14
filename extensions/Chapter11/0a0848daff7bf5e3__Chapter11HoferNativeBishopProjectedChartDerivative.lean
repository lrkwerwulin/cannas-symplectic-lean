import CannasHarness.Chapter11HoferNativeBishopSameAffineChartWindow

/-! The actual projected target coordinate derivative on the same
true open window is the fixed linear projection of the already
checked observed derivative. The bound refers to the original
prelimit maps, not a differentiable limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 700000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem NativeBishopActualProjectedC0Window.actual_coordinate_derivative_cap
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x) (G : ℝ)
    (hG : ∀ n z,z∈U n→
      DifferentiableAt ℝ (fun q=>(a n q,j (u n q))) z ∧
      ‖fderiv ℝ (fun q=>(a n q,j (u n q))) z‖≤G) :
    let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
    let f := fun n q=>W.chart (a n q,u n q)
    let obs := fun n q=>(a n q,j (u n q))
    ∀ᶠ n in atTop,∀ z∈ball x W.radius,
      HasFDerivAt (f n) (D.comp (fderiv ℝ (obs n) z)) z ∧
      ‖fderiv ℝ (f n) z‖≤‖D‖*G := by
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
  let f := fun n q=>W.chart (a n q,u n q)
  let obs := fun n q=>(a n q,j (u n q))
  dsimp only
  filter_upwards [W.same_true_windows] with n hn
  intro z hz
  have hz' : z∈closedBall x W.radius := ball_subset_closedBall hz
  have hEq : f n=ᶠ[𝓝 z] fun q=>D (obs n q-g x) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      (fun q hq=>W.exact_forward _ (hn.2 q (ball_subset_closedBall hq)).1)
  have hD := hG n z (hn.1 hz')
  have hF : HasFDerivAt (f n) (D.comp (fderiv ℝ (obs n) z)) z :=
    (D.hasFDerivAt.comp z (hD.1.hasFDerivAt.sub_const (g x))).congr_of_eventuallyEq hEq
  refine ⟨hF,?_⟩
  rw [hF.fderiv]
  exact (D.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hD.2 (norm_nonneg _))

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "TB" => TangentBundle IE M

/-- This specialization uses exactly the earlier native derivative
cap on each selected row, without choosing a new center, speed or
subsequence. -/
theorem actual_native_bishop_same_unweighted_projected_derivative_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (κ : ℕ→ℕ) (g : P→ℝ×V) (x : P)
    (W : NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (F.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (F.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x) :
    let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
    let u := fun n=>nativeBubbleProjection (F.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (F.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let f := fun n q=>W.chart (a n q,u n q)
    let obs := fun n q=>(a n q,j (u n q))
    ∀ᶠ n in atTop,∀ z∈ball x W.radius,
      HasFDerivAt (f n) (D.comp (fderiv ℝ (obs n) z)) z ∧
      ‖fderiv ℝ (f n) z‖≤‖D‖*4 :=
  W.actual_coordinate_derivative_cap 4 (fun n z hz=>
    (actual_native_bishop_same_far_affine_observed_estimate F j hj S (κ n)).2.2 z hz)

#print axioms NativeBishopActualProjectedC0Window.actual_coordinate_derivative_cap
#print axioms actual_native_bishop_same_unweighted_projected_derivative_cap
end CannasHarness.Smooth.Ch11HoferNativeBubble
