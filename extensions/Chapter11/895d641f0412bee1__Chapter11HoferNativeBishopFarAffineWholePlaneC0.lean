import CannasHarness.Chapter11HoferNativeBishopFarAffineC0Diagonal

/-! The actual original far-depth disks give one genuinely nested
entire-plane value limit. The observations are not taken in an
unrelated target chart, and no statement on convergence of jets
is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_far_affine_same_strict_rows_whole_plane_C0
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop) :
    let f := fun n=>nativeBishopAffineObserved j (F.projection (σ n+S.tail))
      (F.height (σ n+S.tail)) (S.center (σ n)) (S.scale (σ n))
    ∃ (τ : ℕ→ℕ) (g : P→ℝ×V),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      (∀ L : ℝ,∀ᶠ n in atTop,closedBall (0:P) L⊆
        nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r) ∧
      (g 0).1=0 ∧ (∀ z,(g z).2∈range j) ∧ LipschitzWith (4:NNReal) g ∧
      (∀ L : ℝ,TendstoUniformlyOn (fun n=>f (τ n)) g atTop (closedBall (0:P) L)) ∧
      TendstoLocallyUniformly (fun n=>f (τ n)) g atTop := by
  classical
  let f := fun n=>nativeBishopAffineObserved j (F.projection (σ n+S.tail))
    (F.height (σ n+S.tail)) (S.center (σ n)) (S.scale (σ n))
  have hFixed (s : ℕ→ℕ) (hs : StrictMono s) (m : ℕ) :
      ∃ (t : ℕ→ℕ) (v : P→ℝ×V),StrictMono t ∧
        TendstoUniformlyOn (fun n=>f (s (t n))) v atTop (closedBall (0:P) ((m:ℝ)+1)) := by
    let B := closedBall (0:P) ((m:ℝ)+1)
    have hFar' := hFar.comp hs.tendsto_atTop
    obtain ⟨t,g,ht,_,_,_,_,_,_,hg⟩ :=
      actual_native_bishop_far_affine_subsequence_fixed_ball_C0 F hr j hj S (σ∘s) (hσ.comp hs)
        hFar' ((m:ℝ)+1) (by positivity)
    let v : P→ℝ×V := fun z=>if hz : z∈B then g ⟨z,hz⟩ else 0
    refine ⟨t,v,ht,?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hg ε hε] with n hn
    intro z hz
    rw [show v z=g ⟨z,hz⟩ from dif_pos hz]
    exact hn ⟨z,hz⟩
  obtain ⟨τ,g,hτ,hUi,hLoc⟩ := native_hofer_affine_C0_exhaustion_same_diagonal f hFixed
  have hU (L : ℝ) : ∀ᶠ n in atTop,closedBall (0:P) L⊆
      nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r :=
    hτ.tendsto_atTop.eventually
      ((S.actual_same_radial_depth_escape_affine_whole_plane hr σ hσ hFar).2.1 L)
  have hPt (z : P) : Tendsto (fun n=>f (τ n) z) atTop (𝓝 (g z)) :=
    (hUi ‖z‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)
  have h0 : (g 0).1=0 := by
    have hh := (continuous_fst.tendsto (g 0)).comp (hPt 0)
    change Tendsto (fun n=>(f (τ n) 0).1) atTop (𝓝 (g 0).1) at hh
    have he : (fun n=>(f (τ n) 0).1)=fun _ : ℕ=>(0:ℝ) := funext fun n=>
      (actual_native_bishop_same_far_affine_observed_estimate F j hj S (σ (τ n))).1
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hRange (z : P) : (g z).2∈range j :=
    (isCompact_range hj.continuous).isClosed.mem_of_tendsto
      ((continuous_snd.tendsto (g z)).comp (hPt z))
      (Eventually.of_forall (fun n=>⟨nativeBubbleProjection (F.projection (σ (τ n)+S.tail))
        (S.center (σ (τ n))) (S.scale (σ (τ n))) z,rfl⟩))
  have hLip : LipschitzWith (4:NNReal) g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    let L := max ‖x‖ ‖y‖
    let B := closedBall (0:P) L
    have hx : x∈B := mem_closedBall_zero_iff.mpr (le_max_left _ _)
    have hy : y∈B := mem_closedBall_zero_iff.mpr (le_max_right _ _)
    apply le_of_tendsto ((hPt x).dist (hPt y))
    filter_upwards [hU L] with n hn
    have hPair := actual_native_bishop_same_far_affine_observed_estimate F j hj S (σ (τ n))
    have hB : LipschitzOnWith (4:NNReal) (f (τ n)) B := by
      apply (convex_closedBall (0:P) L).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      · exact fun z hz=>(hPair.2.2 z (hn hz)).1
      · intro z hz
        exact_mod_cast (hPair.2.2 z (hn hz)).2
    exact (lipschitzOnWith_iff_dist_le_mul.mp hB) x hx y hy
  exact ⟨τ,g,hτ,fun _ _ h=>Nat.add_lt_add_right (hσ (hτ h)) _,hU,h0,hRange,hLip,hUi,hLoc⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [NormedSpace ℝ V] in
/-- The whole-plane observed value limit has a genuine continuous
native projection, with pointwise convergence in the original
manifold topology. Only topological embedding is needed here. -/
theorem native_hofer_whole_plane_C0_lift_original_manifold
    (j : M→V) (hEmb : IsEmbedding j) (u : ℕ→P→M) (a : ℕ→P→ℝ) (g : P→ℝ×V)
    (hg : Continuous g) (hG : ∀ z,(g z).2∈range j)
    (hLim : ∀ L : ℝ,TendstoUniformlyOn (fun n z=>(a n z,j (u n z))) g atTop (closedBall (0:P) L)) :
    ∃ v : P→M, Continuous v ∧ (∀ z,j (v z)=(g z).2) ∧
      ∀ z,Tendsto (fun n=>u n z) atTop (𝓝 (v z)) := by
  classical
  let v := fun z=>(hG z).choose
  have hv (z : P) : j (v z)=(g z).2 := (hG z).choose_spec
  have hEq : j∘v=fun z=>(g z).2 := funext hv
  refine ⟨v,hEmb.continuous_iff.mpr (hEq.symm ▸ hg.snd),hv,?_⟩
  intro z
  apply hEmb.tendsto_nhds_iff.mpr
  rw [hv z]
  exact (continuous_snd.tendsto (g z)).comp
    ((hLim ‖z‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl))

#print axioms actual_native_bishop_far_affine_same_strict_rows_whole_plane_C0
#print axioms native_hofer_whole_plane_C0_lift_original_manifold
end CannasHarness.Smooth.Ch11HoferNativeBubble
