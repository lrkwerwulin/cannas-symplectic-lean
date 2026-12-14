import CannasHarness.Chapter11HoferNativeBishopFarAffineObservedBound
import CannasHarness.Chapter11HoferCompactMetricSliceAscoli

/-! True interior extraction on each fixed compact ball, in the
same observed affine sequence. This is only uniform value
convergence. The actual center jet need not pass to this limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
open Ch11HoferNativeAscoli
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- The subsequence is really a subsequence of the specified
actual far-depth indices, not an independently chosen family. -/
theorem actual_native_bishop_far_affine_subsequence_fixed_ball_C0
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop)
    (L : ℝ) (hL : 0≤L) :
    let B := closedBall (0:P) L
    let f := fun n=>nativeBishopAffineObserved j (F.projection (σ n+S.tail))
      (F.height (σ n+S.tail)) (S.center (σ n)) (S.scale (σ n))
    ∃ (τ : ℕ→ℕ) (g : C(↥B,ℝ×V)), StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      (∀ n,B⊆nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r) ∧
      (∀ n,LipschitzOnWith (4:NNReal) (f (τ n)) B) ∧ LipschitzWith (4:NNReal) g ∧
      (g ⟨0,mem_closedBall_self hL⟩).1=0 ∧
      (∀ x : ↥B,(g x).1∈Icc (-(4*L)) (4*L) ∧ (g x).2∈range j) ∧
      TendstoUniformly (fun n (x : ↥B)=>f (τ n) x.1) g atTop := by
  let B := closedBall (0:P) L
  let f := fun n=>nativeBishopAffineObserved j (F.projection (σ n+S.tail))
    (F.height (σ n+S.tail)) (S.center (σ n)) (S.scale (σ n))
  let U := fun n=>nativeBubbleAffine (S.center (σ n)) (S.scale (σ n)) ⁻¹' nativeHoferRoundDisk r
  let x₀ : ↥B := ⟨0,mem_closedBall_self hL⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((S.actual_same_radial_depth_escape_affine_whole_plane hr σ hσ hFar).2.1 L)
  have hLip (n : ℕ) (hn : N≤n) : LipschitzOnWith (4:NNReal) (f n) B := by
    have he := actual_native_bishop_same_far_affine_observed_estimate F j hj S (σ n)
    change (f n 0).1=0 ∧ _ ∧ (∀ z∈U n,DifferentiableAt ℝ (f n) z ∧
      ‖fderiv ℝ (f n) z‖≤4) at he
    apply (convex_closedBall (0:P) L).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    · exact fun z hz=>(he.2.2 z (hN n hn hz)).1
    · intro z hz
      exact_mod_cast (he.2.2 z (hN n hn hz)).2
  let a := fun n (x : ↥B)=>f (N+n) x.1
  have hALip (n : ℕ) : LipschitzWith (4:NNReal) (a n) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    exact (lipschitzOnWith_iff_dist_le_mul.mp (hLip (N+n) (Nat.le_add_right _ _))) x.1 x.2 y.1 y.2
  let Q : Set (ℝ×V) := Icc (-(4*L)) (4*L) ×ˢ range j
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_range hj.continuous)
  have hZero (n : ℕ) : (f n 0).1=0 :=
    (actual_native_bishop_same_far_affine_observed_estimate F j hj S (σ n)).1
  have haRange (n : ℕ) (x : ↥B) : a n x∈Q := by
    have hd := (lipschitzWith_iff_dist_le_mul.mp (hALip n)) x x₀
    have hh := norm_fst_le (a n x-a n x₀)
    change ‖(a n x).1-(f (N+n) 0).1‖≤‖a n x-a n x₀‖ at hh
    rw [hZero,sub_zero] at hh
    have hz : dist x x₀≤L := x.2
    have h : ‖(a n x).1‖≤4*L :=
      hh.trans ((by simpa only [dist_eq_norm,NNReal.coe_ofNat] using hd : ‖a n x-a n x₀‖≤(4:ℝ)*dist x x₀).trans
        (mul_le_mul_of_nonneg_left hz (by norm_num)))
    rw [Real.norm_eq_abs] at h
    exact ⟨abs_le.mp h,⟨nativeBubbleProjection (F.projection (σ (N+n)+S.tail))
      (S.center (σ (N+n))) (S.scale (σ (N+n))) x.1,rfl⟩⟩
  have hEqui : Equicontinuous a := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    refine ⟨ε/4,by positivity,?_⟩
    intro x y hxy n
    exact ((lipschitzWith_iff_dist_le_mul.mp (hALip n)) x y).trans_lt (by
      change 4*dist x y<ε
      linarith)
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:P) L)
  obtain ⟨φ,g,hφ,hgQ,hUni⟩ := actual_metric_slice_ascoli_subsequence a
    (fun n=>(hALip n).continuous) Q hQ haRange hEqui
  let τ : ℕ→ℕ := fun n=>N+φ n
  have hτ : StrictMono τ := fun _ _ h=>Nat.add_lt_add_left (hφ h) _
  have hfLim : TendstoUniformly (fun n (z : ↥B)=>f (τ n) z.1) g atTop := hUni
  have hgLip : LipschitzWith (4:NNReal) g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    exact le_of_tendsto' ((hUni.tendsto_at x).dist (hUni.tendsto_at y))
      (fun n=>(lipschitzWith_iff_dist_le_mul.mp (hALip (φ n))) x y)
  have hg₀ : (g x₀).1=0 := by
    have hh := (continuous_fst.tendsto (g x₀)).comp (hfLim.tendsto_at x₀)
    have he : (fun n=>(f (τ n) x₀.1).1)=fun _ : ℕ=>(0:ℝ) :=
      funext fun n=>hZero (τ n)
    change Tendsto (fun n=>(f (τ n) x₀.1).1) atTop (𝓝 (g x₀).1) at hh
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  exact ⟨τ,g,hτ,fun _ _ h=>Nat.add_lt_add_right (hσ (hτ h)) _,
    fun n=>hN (τ n) (Nat.le_add_right _ _),
    fun n=>hLip (τ n) (Nat.le_add_right _ _),hgLip,hg₀,hgQ,hfLim⟩

#print axioms actual_native_bishop_far_affine_subsequence_fixed_ball_C0
end CannasHarness.Smooth.Ch11HoferNativeBubble
