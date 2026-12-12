import CannasHarness.Chapter11HoferNativeCompactFillingChartExclusion

/-! The excluded set belongs to the given compact embedded filling.
For every genuine Cayley seam point in the actual small target buffer
the chart inverse is the real point of that very filling, not an
arbitrarily chosen local disk parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_true_filling_seam_of_exclusion
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (center : P) (height s δ : ℝ)
    (hSource : Q.source=ball (0:W) s)
    (hSlice : ∀ w∈ball (0:P) s,Q (w,0)=(height,ι (center+w)))
    (hEx : NativeHoferCompactFillingExclusion Q ι K center height s δ)
    (n : ℕ) (z : P) (hz : z.1=0) :
    let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let k := F.filling n (T z)
    let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
    y∈Q.target→‖Q.symm y‖≤δ→
    k∈K ∧ k-center∈ball (0:P) s ∧ ‖k-center‖≤δ ∧
      y=(height,ι k) ∧ Q.symm y=(k-center,0) := by
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let k := F.filling n (T z)
  let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
  dsimp only
  intro hy hsmall
  change y∈Q.target at hy
  change ‖Q.symm y‖≤δ at hsmall
  have hEdge := actual_native_cayley_boundary_trace hr (hρ n) (nativeCayleyRadialDir (b n))
    (native_cayley_radial_dir_unit (b n)) (F.projection n) ι (F.filling n) (F.height n)
    (F.boundaryHeight n) (F.boundaryHeight n-height) K (F.filling_image n)
    (F.disk_constant_height n) (F.boundary_filling n) z hz
  have hk : k∈K := hEdge.2.2.2
  have hY : y=(height,ι k) := Prod.ext (hEdge.2.1.trans (by ring)) hEdge.2.2.1
  have hsmall' : Q.symm (height,ι k)∈closedBall (0:W) δ :=
    mem_closedBall_zero_iff.mpr (hY ▸ hsmall)
  obtain ⟨hLoc,hInv⟩ := hEx.actual_local_inverse_lift hSource hSlice k hk (hY ▸ hy) hsmall'
  have hInv' : Q.symm y=(k-center,0) := (congrArg Q.symm hY).trans hInv
  have hN : ‖k-center‖≤δ := by
    have h := (norm_fst_le (Q.symm y)).trans hsmall
    rw [hInv'] at h
    exact h
  exact ⟨hk,hLoc,hN,hY,hInv'⟩

theorem actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding
    [T2Space M]
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (center : P) (height s : ℝ)
    (hs : 0<s) (hc : center∈K) (hK : IsCompact K) (hι : ContinuousOn ι K) (hEmb : Set.InjOn ι K)
    (hSource : Q.source=ball (0:W) s)
    (hSlice : ∀ w∈ball (0:P) s,Q (w,0)=(height,ι (center+w))) :
    ∃ δ : ℝ,NativeHoferCompactFillingExclusion Q ι K center height s δ ∧
      ∀ n z,z.1=0→
        let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        let k := F.filling n (T z)
        let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
        y∈Q.target→‖Q.symm y‖≤δ→
        k∈K ∧ k-center∈ball (0:P) s ∧ ‖k-center‖≤δ ∧
          y=(height,ι k) ∧ Q.symm y=(k-center,0) := by
  have h0 : (0:W)∈Q.source := hSource.symm ▸ mem_ball_self hs
  have hCenter : Q 0=(height,ι center) := by
    simpa only [Prod.mk_zero_zero,add_zero] using hSlice (0:P) (mem_ball_self hs)
  obtain ⟨δ,hδ⟩ := actual_native_hofer_compact_filling_excluding_chart_buffer Q ι K center height s
    hs hc hK hι hEmb h0 hCenter
  exact ⟨δ,hδ,actual_native_bishop_Cayley_true_filling_seam_of_exclusion F hr b ρ hρ
    Q center height s δ hSource hSlice hδ⟩

#print axioms actual_native_bishop_Cayley_true_filling_seam_of_exclusion
#print axioms actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding
end CannasHarness.Smooth.Ch11HoferNativeBoundary
