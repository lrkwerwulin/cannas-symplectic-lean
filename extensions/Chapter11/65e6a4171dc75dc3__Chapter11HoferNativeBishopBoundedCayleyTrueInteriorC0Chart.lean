import CannasHarness.Chapter11HoferNativeBishopActualBoundedDepthCayleyLimit
import CannasHarness.Chapter11HoferNativeBishopSameAffineChartWindow

/-! True target charts at any strictly left point of the same
actual bounded-depth diagonal, without a preassigned global chart.
The domain fold was used for C⁰ only and is removed on the true window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

def nativeBishopCayleyHalfScale : P→L[ℝ]P := (1/2:ℝ) • ContinuousLinearMap.id ℝ P

theorem native_bishop_cayley_half_scale_apply (z : P) :
    nativeBishopCayleyHalfScale z=nativeBubbleAffine 0 (1/2) z := by
  simp [nativeBishopCayleyHalfScale,nativeBubbleAffine]

theorem native_bishop_cayley_half_scale_Lipschitz :
    LipschitzWith (1/2:NNReal) nativeBishopCayleyHalfScale := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  simp [nativeBishopCayleyHalfScale,norm_smul]

theorem native_bishop_cayley_half_scale_closed_left {z : P} (hz : z∈nativeBishopClosedCayleyLeft) :
    nativeBishopCayleyHalfScale z∈nativeBishopClosedCayleyLeft := by
  change z.1≤0 at hz
  change (1/2:ℝ)*z.1≤0
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz

theorem native_bishop_cayley_half_scale_open_left {z : P} (hz : z∈nativeHoferCROpenLeft) :
    nativeBishopCayleyHalfScale z∈nativeHoferCROpenLeft := by
  change z.1<0 at hz
  change (1/2:ℝ)*z.1<0
  exact mul_neg_of_pos_of_neg (by norm_num) hz

/-- Transport one genuine C⁰ target chart to the actual maps on a
smaller true window; no artificial extension survives in the statement
of the source conditions. -/
def NativeBishopActualProjectedC0Window.restrict_to_exact_original_rows
    {j : M→V} {u₀ u : ℕ→P→M} {a₀ a : ℕ→P→ℝ} {U₀ U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u₀ a₀ U₀ g x)
    (ρ : ℝ) (hρ : 0<ρ) (hρW : ρ≤W.radius)
    (hEq : ∀ n q,q∈closedBall x ρ→(a₀ n q,u₀ n q)=(a n q,u n q))
    (hU : ∀ᶠ n in atTop,closedBall x ρ⊆U n) :
    NativeBishopActualProjectedC0Window (E:=E) j u a U g x := by
  have hSub : closedBall x ρ⊆closedBall x W.radius := closedBall_subset_closedBall hρW
  exact {
    v := W.v
    continuous_v := W.continuous_v
    exact_v := W.exact_v
    leftProjection := W.leftProjection
    actual_leftInverse := W.actual_leftInverse
    chart := W.chart
    smooth_forward := W.smooth_forward
    smooth_inverse := W.smooth_inverse
    exact_forward := W.exact_forward
    radius := ρ
    buffer := W.buffer
    radius_pos := hρ
    buffer_pos := W.buffer_pos
    anchor_source := W.anchor_source
    anchor_coordinate := W.anchor_coordinate
    target_buffer := W.target_buffer
    limit_true_window := fun q hq=>W.limit_true_window q (hSub hq)
    same_true_windows := by
      filter_upwards [W.same_true_windows,hU] with n hn hUn
      refine ⟨hUn,fun q hq=>?_⟩
      exact hEq n q hq ▸ hn.2 q (hSub hq)
    actual_coordinate_value_limit :=
      (W.actual_coordinate_value_limit.mono hSub).congr
        (Eventually.of_forall fun n q hq=>congrArg W.chart (hEq n q hq)) }

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

namespace NativeBishopActualBoundedDepthCayleyC0

def halfProjection (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) (n : ℕ) (z : P) : M :=
  let k := σ (L.τ n)
  F.projection (k+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r k (nativeBishopCayleyHalfScale z))

def halfHeight (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) (n : ℕ) (z : P) : ℝ :=
  let k := σ (L.τ n)
  F.height (k+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r k (nativeBishopCayleyHalfScale z))-
    (F.boundaryHeight (k+S.tail)-a₀)

def clampedHalfObservation (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) : P→ℝ×V :=
  L.g∘nativeBishopCayleyHalfScale∘nativeBishopClosedCayleyRetract

theorem true_interior_projected_chart [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j) (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (x : P) (hx : x.1<0) :
    ∃ W : NativeBishopActualProjectedC0Window (E:=E) j L.halfProjection L.halfHeight
      (fun _=>nativeHoferCROpenLeft) L.clampedHalfObservation x,
      (closedBall x W.radius⊆nativeHoferCROpenLeft) ∧
      ∀ z∈nativeBishopClosedCayleyLeft,W.v z=L.v (nativeBishopCayleyHalfScale z) := by
  let c := nativeBishopClosedCayleyRetract
  let s := nativeBishopCayleyHalfScale
  let v := fun n=>L.halfProjection n∘c
  let a := fun n=>L.halfHeight n∘c
  let g := L.clampedHalfObservation
  have hL : LipschitzWith (4:NNReal) g := by
    have h := (L.observed_limit_Lipschitz.comp native_bishop_cayley_half_scale_Lipschitz).comp
      native_bishop_closed_cayley_retract_lipschitz
    have he : (8:NNReal)*(1/2)*1=4 := by norm_num
    exact he ▸ h
  have hR (z : P) : (g z).2∈range j :=
    ⟨L.v (s (c z)),L.common_original_projection _⟩
  have hMap (A : ℝ) : MapsTo (s∘c) (closedBall (0:P) A)
      (closedBall (0:P) A∩nativeBishopClosedCayleyLeft) := by
    intro z hz
    have hDist : dist ((s∘c) z) ((s∘c) 0)≤dist z 0 := by
      have h := (lipschitzWith_iff_dist_le_mul.mp
        (native_bishop_cayley_half_scale_Lipschitz.comp native_bishop_closed_cayley_retract_lipschitz)) z 0
      have hC : (↑((1/2:NNReal)*1):ℝ)=1/2 := by norm_num
      exact h.trans (by rw [hC]; linarith [dist_nonneg (x:=z) (y:=(0:P))])
    have h0 : (s∘c) 0=0 := by
      rw [Function.comp_apply,show c 0=0 from native_bishop_closed_cayley_retract_eq
        (show (0:ℝ)≤0 from le_rfl)]
      exact map_zero s
    rw [h0] at hDist
    exact ⟨hDist.trans hz,native_bishop_cayley_half_scale_closed_left
      (native_bishop_closed_cayley_retract_mem z)⟩
  have hLim (A : ℝ) : TendstoUniformlyOn (fun n z=>(a n z,j (v n z))) g atTop (closedBall (0:P) A) :=
    ((L.value_tend A).comp (s∘c)).mono (hMap A)
  obtain ⟨W⟩ := actual_native_bishop_same_affine_C0_forces_true_projected_chart_window
    j hj hEmb hInj v a (fun _=>univ) (fun _=>Eventually.of_forall fun _=>subset_univ _)
    g hL hR hLim x
  let ρ := min W.radius (-x.1)/2
  have hMin : 0<min W.radius (-x.1) := lt_min W.radius_pos (neg_pos.mpr hx)
  have hρ : 0<ρ := half_pos hMin
  have hρW : ρ≤W.radius := (half_lt_self hMin).le.trans (min_le_left _ _)
  have hρx : ρ< -x.1 := (half_lt_self hMin).trans_le (min_le_right _ _)
  have hU : closedBall x ρ⊆nativeHoferCROpenLeft := by
    intro z hz
    have hz' : ‖z-x‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hs₀ : z.1-x.1≤‖z-x‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,Prod.fst_sub] using (norm_fst_le (z-x)))
    change z.1<0
    linarith
  let W' := W.restrict_to_exact_original_rows ρ hρ hρW
    (u:=L.halfProjection) (a:=L.halfHeight) (U:=fun _=>nativeHoferCROpenLeft)
    (fun n z hz=>by
      have hc : c z=z := native_bishop_closed_cayley_retract_eq (show z.1≤0 from
        (show z.1<0 from hU hz).le)
      change (L.halfHeight n (c z),L.halfProjection n (c z))=(L.halfHeight n z,L.halfProjection n z)
      rw [hc])
    (Eventually.of_forall fun _=>hU)
  refine ⟨W',hU,fun z hz=>hEmb.injective ?_⟩
  have hc : c z=z := native_bishop_closed_cayley_retract_eq hz
  change j (W.v z)=j (L.v (s z))
  rw [W.exact_v,L.common_original_projection]
  change (L.g (s (c z))).2=(L.g (s z)).2
  rw [hc]

end NativeBishopActualBoundedDepthCayleyC0

#print axioms native_bishop_cayley_half_scale_Lipschitz
#print axioms NativeBishopActualBoundedDepthCayleyC0.true_interior_projected_chart
end CannasHarness.Smooth.Ch11HoferNativeBubble

