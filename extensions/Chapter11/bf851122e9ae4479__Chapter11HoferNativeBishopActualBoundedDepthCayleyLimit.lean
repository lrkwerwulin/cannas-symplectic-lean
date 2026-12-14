import CannasHarness.Chapter11HoferNativeBishopClosedCayleyValueExtraction

/-! The bounded actual geometric branch gives one native continuous
half-plane and the same original moving-center value convergence. Its
actual interior and seam jets are not recovered by the C⁰ argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem native_hofer_observed_values_at_moving_closed_cayley_points
    {Y : Type*} [MetricSpace Y]
    (f : ℕ→P→Y) (g : P→Y) (c : NNReal)
    (hLip : ∀ n,LipschitzOnWith c (f n) nativeBishopClosedCayleyLeft)
    (hCon : ∀ L : ℝ,TendstoUniformlyOn f g atTop (closedBall (0:P) L∩nativeBishopClosedCayleyLeft))
    (z : ℕ→P) (x : P) (hz : ∀ n,z n∈nativeBishopClosedCayleyLeft) (hx : x∈nativeBishopClosedCayleyLeft)
    (hZ : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n=>f n (z n)) atTop (𝓝 (g x)) := by
  have hPt : Tendsto (fun n=>f n x) atTop (𝓝 (g x)) :=
    (hCon ‖x‖).tendsto_at ⟨mem_closedBall_zero_iff.mpr le_rfl,hx⟩
  apply hPt.congr_dist
  have hDist : Tendsto (fun n=>dist x (z n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [dist_self] using ht.dist hZ
  have hCon0 : Tendsto (fun n=>(c:ℝ)*dist x (z n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun _ : ℕ=>(c:ℝ)) atTop (𝓝 (c:ℝ)) := tendsto_const_nhds
    simpa only [mul_zero] using ht.mul hDist
  exact squeeze_zero (fun _=>dist_nonneg) (fun n=>
    (lipschitzOnWith_iff_dist_le_mul.mp (hLip n)) x hx (z n) (hz n)) hCon0

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

structure NativeBishopActualBoundedDepthCayleyC0
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (a₀ : ℝ)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) where
  τ : ℕ→ℕ
  strict_refine : StrictMono τ
  strict_actual : StrictMono (fun n=>σ (τ n)+S.tail)
  d : ℝ
  depth_nonneg : 0≤d
  depth_tend : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ (τ n))) (S.center (σ (τ n))))
    atTop (𝓝 d)
  center_tend : Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ (τ n))) (S.center (σ (τ n))))
    atTop (𝓝 ((-d,0):P))
  g : P→ℝ×V
  v : P→M
  observed_limit_Lipschitz : LipschitzWith (8:NNReal) g
  native_limit_continuous : Continuous v
  common_original_projection : ∀ z,j (v z)=(g z).2
  value_tend : ∀ L : ℝ,TendstoUniformlyOn
    (fun n=>nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (σ (τ n)+S.tail) (σ (τ n)))
    g atTop (closedBall (0:P) L∩nativeBishopClosedCayleyLeft)
  native_projection_tend : ∀ z∈nativeBishopClosedCayleyLeft,Tendsto
    (fun n=>F.projection (σ (τ n)+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r (σ (τ n)) z))
    atTop (𝓝 (v z))
  same_seam : ∀ z : P,z.1=0→(g z).1=a₀ ∧ v z∈ι '' K
  selected_points_strict_and_exact : ∀ n,
    let k := σ (τ n)
    let z := nativeCayleyOriginalCenterPoint r (S.scale k) (S.center k)
    z.1<0 ∧ nativeBishopSelectedDiskChart S.center S.scale r k z=S.center k
  actual_selected_values_tend : Tendsto
    (fun n=>let k:=σ (τ n); let b:=S.center k
      (F.height (k+S.tail) b-(F.boundaryHeight (k+S.tail)-a₀),j (F.projection (k+S.tail) b)))
    atTop (𝓝 (g ((-d,0):P)))

theorem actual_native_bishop_bounded_depth_closed_cayley_native_C0
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j) (a₀ : ℝ)
    (hK : IsCompact K) (hι : ContinuousOn ι K)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hNear : ¬ Tendsto (fun n=>S.scaledDistance (σ n)) atTop atTop) :
    Nonempty (NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) := by
  classical
  rcases S.actual_Cayley_finite_or_escape_on_given_indices hr σ hσ with hFar | hFinite
  · exact (hNear hFar.1).elim
  obtain ⟨s,d,hs,_,hd₀,hd,hZ,_⟩ := hFinite
  obtain ⟨t,g,ht,_,hg,hG,hRange,hSeam⟩ :=
    actual_native_bishop_same_original_closed_cayley_C0_diagonal F hr j hj a₀ hK hι S
      (σ∘s) (hσ.comp hs)
  let τ := s∘t
  have hτ : StrictMono τ := hs.comp ht
  let v := fun z=>(hRange z).choose
  have hv (z : P) : j (v z)=(g z).2 := (hRange z).choose_spec
  have hEq : j∘v=fun z=>(g z).2 := funext hv
  let k := fun n=>σ (τ n)
  let f := fun n=>nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (k n+S.tail) (k n)
  let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (k n)) (S.center (k n))
  let x : P := (-d,0)
  have hz (n : ℕ) : (z n).1<0 ∧ nativeBishopSelectedDiskChart S.center S.scale r (k n) (z n)=S.center (k n) :=
    let h := actual_native_Cayley_original_center_inverse hr (S.scale_pos (k n)) (S.center (k n)) (S.center_inside (k n))
    ⟨h.1,h.2.2.1⟩
  have hzt : Tendsto z atTop (𝓝 x) := hZ.comp ht.tendsto_atTop
  have hx : x∈nativeBishopClosedCayleyLeft := show -d≤0 from neg_nonpos.mpr hd₀
  have hCV := native_hofer_observed_values_at_moving_closed_cayley_points f g 8
    (fun n=>(actual_native_bishop_selected_cayley_observation_closes_left_row F hr j hj a₀ S (k n)).1)
    hG z x (fun n=>(hz n).1.le) hx hzt
  refine ⟨{
    τ := τ
    strict_refine := hτ
    strict_actual := fun _ _ h=>Nat.add_lt_add_right (hσ (hτ h)) _
    d := d
    depth_nonneg := hd₀
    depth_tend := hd.comp ht.tendsto_atTop
    center_tend := hzt
    g := g
    v := v
    observed_limit_Lipschitz := hg
    native_limit_continuous := hEmb.continuous_iff.mpr (hEq.symm ▸ hg.continuous.snd)
    common_original_projection := hv
    value_tend := hG
    native_projection_tend := ?_
    same_seam := ?_
    selected_points_strict_and_exact := hz
    actual_selected_values_tend := ?_ }⟩
  · intro y hy
    apply hEmb.tendsto_nhds_iff.mpr
    rw [hv y]
    exact (continuous_snd.tendsto (g y)).comp
      ((hG ‖y‖).tendsto_at ⟨mem_closedBall_zero_iff.mpr le_rfl,hy⟩)
  · intro y hy
    obtain ⟨hA,p,hp,hep⟩ := hSeam y hy
    exact ⟨hA,⟨p,hp,hEmb.injective (hep.trans (hv y).symm)⟩⟩
  · refine hCV.congr (fun n=>?_ )
    change (F.height (k n+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r (k n) (z n))-
      (F.boundaryHeight (k n+S.tail)-a₀),j (F.projection (k n+S.tail)
        (nativeBishopSelectedDiskChart S.center S.scale r (k n) (z n))))=
      (F.height (k n+S.tail) (S.center (k n))-(F.boundaryHeight (k n+S.tail)-a₀),
        j (F.projection (k n+S.tail) (S.center (k n))))
    rw [(hz n).2]

#print axioms native_hofer_observed_values_at_moving_closed_cayley_points
#print axioms actual_native_bishop_bounded_depth_closed_cayley_native_C0
end CannasHarness.Smooth.Ch11HoferNativeBubble

