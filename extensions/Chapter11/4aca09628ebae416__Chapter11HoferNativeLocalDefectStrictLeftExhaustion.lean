import CannasHarness.Chapter11HoferNativeSameLimitExactFiniteConcentration

/-! The actual open left half-plane is exhausted by increasing compact
sets with a true seam margin. Their images under the same original
Cayley maps shrink to the one original physical source-circle center.
No statement about ordinary row convergence at a fixed physical
neighborhood is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
noncomputable section
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "rad" => nativeHoferEuclideanRadius

def nativeHoferCayleyStrictLeftExhaustion (R : ℕ) : Set P :=
  closedBall (0:P) (R:ℝ)∩{z : P | z.1≤ -(1/((R:ℝ)+1))}

theorem native_hofer_cayley_strict_left_exhaustion_data :
    Monotone nativeHoferCayleyStrictLeftExhaustion ∧
    (∀ R,IsCompact (nativeHoferCayleyStrictLeftExhaustion R) ∧
      nativeHoferCayleyStrictLeftExhaustion R⊆nativeHoferCROpenLeft) ∧
    (⋃ R,nativeHoferCayleyStrictLeftExhaustion R)=nativeHoferCROpenLeft := by
  let V := nativeHoferCayleyStrictLeftExhaustion
  let d := fun R : ℕ=>(1:ℝ)/((R:ℝ)+1)
  have hd (R : ℕ) : 0<d R := by dsimp [d]; positivity
  have hA (R : ℕ) : IsCompact (V R) ∧ V R⊆nativeHoferCROpenLeft := by
    refine ⟨(isCompact_closedBall (0:P) (R:ℝ)).inter_right (isClosed_le continuous_fst continuous_const),?_⟩
    intro z hz
    have h : z.1≤ -d R := hz.2
    exact show z.1<0 by linarith only [h,hd R]
  refine ⟨?_,hA,?_⟩
  · intro R N hRN z hz
    have hℝ : (R:ℝ)≤(N:ℝ) := Nat.cast_le.mpr hRN
    have hD : d N≤d R := by
      dsimp only [d]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact ⟨closedBall_subset_closedBall hℝ hz.1,(show z.1≤ -d R from hz.2).trans (neg_le_neg hD)⟩
  · apply Subset.antisymm
    · exact iUnion_subset fun R=>(hA R).2
    · intro z hz
      have hz' : z.1<0 := hz
      have hT : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N,hN⟩ := exists_nat_ge ‖z‖
      have hBig : ∀ᶠ R : ℕ in atTop,‖z‖≤(R:ℝ) :=
        (eventually_ge_atTop N).mono (fun _ h=>hN.trans (Nat.cast_le.mpr h))
      obtain ⟨R,h1,h2⟩ := (hBig.and (hT.eventually (Iio_mem_nhds (neg_pos.mpr hz')))).exists
      exact mem_iUnion.mpr ⟨R,mem_closedBall_zero_iff.mpr h1,by
        have h : d R < -z.1 := h2
        change z.1≤ -d R
        linarith only [h]⟩

theorem native_hofer_cayley_exhaustion_images_shrink_to_same_original_center
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ)
    (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0))
    (p : P)
    (hCenter : Tendsto (fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) 0)
      atTop (𝓝 p))
    (R : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop,
      nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) '' nativeHoferCayleyStrictLeftExhaustion R
        ⊆ball p δ∩nativeHoferRoundDisk r := by
  let q := fun n=>nativeCayleyRadialDir (b n)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (q n)
  have hQ (n : ℕ) : ‖q n‖=1 := native_cayley_radial_dir_unit _
  have hLeft := (native_hofer_cayley_strict_left_exhaustion_data.2.1 R).2
  have hT : Tendsto (fun n=>dist (T n 0) p) atTop (𝓝 0) := by
    simpa only [dist_self] using hCenter.dist (tendsto_const_nhds (x:=p))
  have hScale' : Tendsto (fun n=>ρ n*(2*(R:ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hScale.mul (tendsto_const_nhds (x:=(2*(R:ℝ))))
  have hTotal : Tendsto (fun n=>ρ n*(2*(R:ℝ))+dist (T n 0) p) atTop (𝓝 0) := by
    simpa only [add_zero] using hScale'.add hT
  filter_upwards [hTotal.eventually (Iio_mem_nhds hδ)] with n hn
  rintro y ⟨z,hz,rfl⟩
  have hb : z.1<0 := hLeft hz
  have hN : ‖z‖≤(R:ℝ) := mem_closedBall_zero_iff.mp hz.1
  have hc : rad z≤2*‖z‖ := by
    have h := (native_hofer_original_product_and_complex_chord_bounds z (0:P)).2
    simpa only [nativeHoferEuclideanRadius,dist_zero_right,map_zero,sub_zero] using h
  have hxy : dist (T n z) (T n 0)≤rad (T n z-T n 0) := by
    have h := (native_hofer_original_product_and_complex_chord_bounds (T n z) (T n 0)).1
    simpa only [nativeHoferEuclideanRadius,map_sub] using h
  have hs := native_hofer_Cayley_original_distance_le_rescaled hr (hρ n) (q n) (hQ n)
    (w:=(0:P)) hb.le (by exact le_rfl)
  have hR : rad (T n z-T n 0)≤ρ n*rad z := by simpa only [sub_zero] using hs
  have hd : dist (T n z) (T n 0)≤ρ n*(2*(R:ℝ)) :=
    hxy.trans (hR.trans (mul_le_mul_of_nonneg_left (hc.trans
      (mul_le_mul_of_nonneg_left hN (by norm_num))) (hρ n).le))
  have hnn : ρ n*(2*(R:ℝ))+dist (T n 0) p<δ := hn
  exact ⟨mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_le_add hd (le_refl (dist (T n 0) p))).trans_lt hnn)),
    (native_cayley_cartesian_bijective_open hr (hρ n) (q n) (hQ n)).mapsTo hb⟩

#print axioms native_hofer_cayley_strict_left_exhaustion_data
#print axioms native_hofer_cayley_exhaustion_images_shrink_to_same_original_center
end CannasHarness.Smooth.Ch11HoferNativeBoundary

