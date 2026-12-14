import CannasHarness.Chapter11HoferNativeBishopSameOriginalFarSignedSupplier

/-! Independent check of the original selected row and true
square-domain condition, actual chart columns, one-quarter
coefficient window, and retained original signed energies. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace ActualHoferFarAffineTrueChartSmallSignedRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem literal_same_far_diagonal_rows_true_signed_small_operator_and_energy
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ τ : ℕ→ℕ) (g : P→ℝ×V) (hg : Continuous g) (x : P)
    (W : NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (F.projection (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n))))
      (fun n=>nativeBubbleCenteredHeight (F.height (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n))))
      (fun n=>nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r) g x)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJs : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J (W.v x)) (extChartAt IE (W.v x)).target)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let b := fun n=>S.center (σ (τ n))
    let y := fun n (q : P)=>b n+S.scale (σ (τ n)) • q
    let k := fun n=>σ (τ n)+S.tail
    let u := fun n q=>F.projection (k n) (y n q)
    let a := fun n q=>F.height (k n) (y n q)-F.height (k n) (b n)
    let f := fun n q=>W.chart (a n q,u n q)
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    (∃ d : ℝ,0<d ∧ ∀ᶠ n in atTop,∀ q∈ball x d,
      (y n q).1^2+(y n q).2^2<r^2 ∧
      fderiv ℝ (f n) q ((0,1):P)=A (f n q) (fderiv ℝ (f n) q ((1,0):P)) ∧
        ‖A (f n q)-A 0‖<(1/4:ℝ)) ∧
      ∀ n,actualOpenDomainHoferEnergy α (u n) (a n) {q : P | (y n q).1^2+(y n q).2^2<r^2}=
        ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (k n)) r) := by
  have h := actual_native_bishop_same_original_affine_chart_small_signed_window
    F hr j hj S (σ∘τ) g hg x W hα hX hJ hJJ hJs hPos hV hι hK hKV (1/4) (by norm_num)
  obtain ⟨B⟩ := h.1
  refine ⟨⟨B.domainRadius,B.domain_pos,?_⟩,h.2⟩
  exact B.same_actual_rows.mono (fun _ hn q hq=>
    ⟨hn.1 (ball_subset_closedBall hq),(hn.2.2.2 q hq).2⟩)

#print axioms literal_same_far_diagonal_rows_true_signed_small_operator_and_energy
end ActualHoferFarAffineTrueChartSmallSignedRaw
