import CannasHarness.Chapter11HoferNativeBishopBoundedCayleyTrueInteriorC0Chart
import CannasHarness.Chapter11HoferNativeBishopSameAffineSmallSignedWindow

/-! Same actual Cayley rows and normalized half-speed source. Genuine
left-row derivatives and signed CR, with a true interior chart buffer.
The auxiliary fold never enters the differential equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

namespace NativeBishopActualBoundedDepthCayleyC0

theorem true_half_observed_derivative_cap
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) (z : P) (hz : z∈nativeHoferCROpenLeft) :
    let f := fun q=>(L.halfHeight n q,j (L.halfProjection n q))
    DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖≤4 := by
  let k := σ (L.τ n)
  let f := nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (k+S.tail) k
  let s := nativeBishopCayleyHalfScale
  have hLeft : s z∈nativeBishopClosedCayleyLeft :=
    (show (s z).1<0 from native_bishop_cayley_half_scale_open_left hz).le
  obtain ⟨hD,hCap⟩ := (actual_native_bishop_selected_cayley_observation_closes_left_row
    F hr j hj a₀ S k).2.1 (s z) hLeft
  have hF := hD.hasFDerivAt.comp z s.hasFDerivAt
  change HasFDerivAt (fun q=>(L.halfHeight n q,j (L.halfProjection n q)))
    ((fderiv ℝ f (s z)).comp s) z at hF
  have hS : ‖s‖≤(1/2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro q
    simp [s,nativeBishopCayleyHalfScale,norm_smul]
  refine ⟨hF.differentiableAt,?_⟩
  rw [hF.fderiv]
  calc
    ‖(fderiv ℝ f (s z)).comp s‖≤‖fderiv ℝ f (s z)‖*‖s‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _≤8*(1/2:ℝ) := mul_le_mul hCap hS (norm_nonneg _) (by norm_num)
    _=4 := by norm_num

theorem true_half_rows_smooth_signed_CR
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (n : ℕ) :
    ContMDiffOn IP IE ∞ (L.halfProjection n) nativeHoferCROpenLeft ∧
    ContDiffOn ℝ ∞ (L.halfHeight n) nativeHoferCROpenLeft ∧
    ∀ z∈nativeHoferCROpenLeft,CylindricalCRAt α X (J (L.halfProjection n z))
      (L.halfProjection n) (L.halfHeight n) z := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  let u := nativeHoferBishopCayleyProjection G b ρ n
  let a := nativeHoferBishopCayleyFixedHeight G b ρ a₀ n
  have hρ (i : ℕ) : 0<ρ i := S.scale_pos (k i)
  have hSub : nativeHoferCROpenLeft⊆{z : P|z.1≤0} :=
    fun z hz=>(show z.1<0 from hz).le
  obtain ⟨hu₀,ha₀⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left G hr b ρ a₀ hρ n
  have hu : ContMDiffOn IP IE ∞ u nativeHoferCROpenLeft := hu₀.mono hSub
  have ha : ContDiffOn ℝ ∞ a nativeHoferCROpenLeft := ha₀.mono hSub
  have hMap (z : P) (hz : z∈nativeHoferCROpenLeft) :
      nativeBubbleAffine 0 (1/2) z∈nativeHoferCROpenLeft := by
    rw [←native_bishop_cayley_half_scale_apply]
    exact native_bishop_cayley_half_scale_open_left hz
  have heU : L.halfProjection n=nativeBubbleProjection u 0 (1/2) := by
    funext z
    change u (nativeBishopCayleyHalfScale z)=u (nativeBubbleAffine 0 (1/2) z)
    rw [native_bishop_cayley_half_scale_apply]
  have heA : L.halfHeight n=nativeBubbleHeight a 0 (1/2) 0 := by
    funext z
    change a (nativeBishopCayleyHalfScale z)=a (nativeBubbleAffine 0 (1/2) z)-0
    rw [native_bishop_cayley_half_scale_apply,sub_zero]
  have hCR (z : P) (hz : z∈nativeHoferCROpenLeft) : CylindricalCRAt α X (J (u z)) u a z :=
    actual_native_cayley_chart_interior_CR α X hX J hJJ _ _ (G.isOpen_neighborhood n)
      (G.projection_smooth n) (G.height_smooth n) hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit _) (G.boundaryHeight n-a₀)
      (G.roundClosed_subset n) (G.disk_CR n) z hz
  rw [heU,heA]
  exact ⟨(native_bubble_projection_smoothOn u hu 0 (1/2)).mono hMap,
    (native_bubble_height_smoothOn a ha 0 (1/2) 0).mono hMap,
    fun z hz=>native_bubble_actual_CR_invariance α X J u a native_hofer_CR_open_left_isOpen hu ha
      0 (1/2) 0 z (hMap z hz) (hCR _ (hMap z hz))⟩

theorem true_bounded_cayley_signed_window_at_strict_left
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (x : P) (hx : x.1<0) (η : ℝ) (hη : 0<η) :
    ∃ W : NativeBishopActualProjectedC0Window (E:=E) j L.halfProjection L.halfHeight
      (fun _=>nativeHoferCROpenLeft) L.clampedHalfObservation x,
      Nonempty (NativeBishopActualSmallSignedCRWindow W α X J η) ∧
      closedBall x W.radius⊆nativeHoferCROpenLeft ∧
      ∀ z∈nativeBishopClosedCayleyLeft,W.v z=L.v (nativeBishopCayleyHalfScale z) := by
  obtain ⟨W,hWL,hWV⟩ := L.true_interior_projected_chart hj hEmb hInj x hx
  have hg : Continuous L.clampedHalfObservation :=
    L.observed_limit_Lipschitz.continuous.comp
      (nativeBishopCayleyHalfScale.continuous.comp native_bishop_closed_cayley_retract_lipschitz.continuous)
  have hW := actual_native_bishop_same_affine_uniform_small_signed_window W hg α hα X hX J hJ hJJ
    (hJs (W.v x)) (fun n=>⟨native_hofer_CR_open_left_isOpen,L.true_half_rows_smooth_signed_CR hr hX hJJ n⟩)
    (fun n z hz=>L.true_half_observed_derivative_cap hr hj n z hz) η hη
  exact ⟨W,hW,hWL,hWV⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.true_half_observed_derivative_cap
#print axioms NativeBishopActualBoundedDepthCayleyC0.true_half_rows_smooth_signed_CR
#print axioms NativeBishopActualBoundedDepthCayleyC0.true_bounded_cayley_signed_window_at_strict_left
end CannasHarness.Smooth.Ch11HoferNativeBubble

