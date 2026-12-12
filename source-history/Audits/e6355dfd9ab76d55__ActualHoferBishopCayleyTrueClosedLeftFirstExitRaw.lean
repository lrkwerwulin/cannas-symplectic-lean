import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalWindowsNoExit

/-! The literal Cayley-rescaled original disks in the same actual
controlled Q. The seeds are given as small true filling coordinates
only at the original seam centers; velocity is given only where
the true inverse chart applies. The entire smaller closed left
windows and the same real seam inverse are conclusions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferBishopCayleyTrueClosedLeftFirstExitRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_Cayley_seam_seed_and_conditional_native_speed_prevent_closed_left_exit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {s a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) s a)
    (hs : 0<s) (hc : center∈K) (hK : IsCompact K)
    (hEmb : Topology.IsEmbedding (fun k : K=>ι (k : P)))
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      Q.source=ball (0:W) s ∧ ∀ w∈ball (0:P) s,Q (w,0)=(height,ι (center+w)))
    (p : ℕ→P) (hp : ∀ i,(p i).1=0) (R : ℕ→ℝ) (hR : ∀ i,0<R i)
    (N : ℕ→NNReal)
    (hConditional : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      let y (n : ℕ) (z : P) := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
      let w (n : ℕ) (z : P) := Q.symm (F.height n z-(F.boundaryHeight n-height),F.projection n z)
      ∀ i n z,z∈closedBall (p i) (R i)→z.1≤0→y n z∈Q.target→
        ρ n*‖fderiv ℝ (w n) (T n z)‖≤(N i:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let y (n : ℕ) (z : P) := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
    let w (n : ℕ) (z : P) := Q.symm (F.height n z-(F.boundaryHeight n-height),F.projection n z)
    ∃ δ : ℝ,0<δ ∧ δ<s ∧ closedBall (0:W) δ⊆Q.source ∧
      ∀ m : ℕ→ℝ,(∀ i,m i<δ)→
      (∀ i n,‖F.filling n (T n (p i))-center‖≤m i)→
        let ε := fun i=>min (R i) ((δ-m i)/(2*(1+2*(N i:ℝ))))
        (∀ i,0<ε i ∧ ε i≤R i) ∧
        (∀ i n z,z∈closedBall (p i) (ε i)→z.1≤0→
          y n z∈Q.target ∧ ‖Q.symm (y n z)‖≤m i+2*(N i:ℝ)*dist z (p i) ∧
            ‖Q.symm (y n z)‖<δ ∧ ρ n*‖fderiv ℝ (w n) (T n z)‖≤(N i:ℝ)) ∧
        ∀ i n z,z∈closedBall (p i) (ε i)→z.1=0→
          let k := F.filling n (T n z)
          k∈K ∧ y n z=(height,ι k) ∧ Q.symm (y n z)=(k-center,0) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let y (n : ℕ) (z : P) := (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))
  have hι : ContinuousOn ι K := continuousOn_iff_continuous_restrict.mpr hEmb.continuous
  have hInj : InjOn ι K := by
    intro x hx w hw h
    exact congrArg Subtype.val (hEmb.injective (a₁:=⟨x,hx⟩) (a₂:=⟨w,hw⟩) h)
  obtain ⟨hSource,hSlice⟩ := hChart
  obtain ⟨δ,hδ,hLift⟩ := actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding
    F hr b ρ hρ Q center height s hs hc hK hι hInj hSource hSlice
  refine ⟨δ,hδ.radius_pos,hδ.radius_lt,hδ.inside_source,?_⟩
  intro m hm hSmall
  have hSeed (i n : ℕ) : y n (p i)∈Q.target ∧ ‖Q.symm (y n (p i))‖≤m i := by
    let k := F.filling n (T n (p i))
    have hnear : k-center∈ball (0:P) s :=
      mem_ball_zero_iff.mpr (((hSmall i n).trans_lt (hm i)).trans hδ.radius_lt)
    have hPair : (k-center,0)∈Q.source := by
      rw [hSource,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.mp hnear
    have hEdge := actual_native_cayley_boundary_trace hr (hρ n) (nativeCayleyRadialDir (b n))
      (native_cayley_radial_dir_unit (b n)) (F.projection n) ι (F.filling n) (F.height n)
      (F.boundaryHeight n) (F.boundaryHeight n-height) K (F.filling_image n)
      (F.disk_constant_height n) (F.boundary_filling n) (p i) (hp i)
    have hY : y n (p i)=(height,ι k) := Prod.ext (hEdge.2.1.trans (by ring)) hEdge.2.2.1
    have hQ : Q (k-center,0)=y n (p i) := by
      refine (hSlice _ hnear).trans ((congrArg (fun u=>(height,ι u)) ?_).trans hY.symm)
      abel
    refine ⟨hQ ▸ Q.map_source hPair,?_⟩
    rw [←hQ,Q.left_inv hPair,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact hSmall i n
  obtain ⟨hRad,hStay⟩ := actual_native_bishop_Cayley_closed_left_windows_from_actual_seam_seeds
    F hr b ρ hρ anchor height center q δ hδ.radius_lt hSource p hp R m hR hm N hSeed hConditional
  refine ⟨hRad,hStay,?_⟩
  intro i n z hz hzero
  have ht := hStay i n z hz hzero.le
  have hh := hLift n z hzero ht.1 ht.2.2.1.le
  exact ⟨hh.1,hh.2.2.2.1,hh.2.2.2.2⟩

#print axioms actual_Cayley_seam_seed_and_conditional_native_speed_prevent_closed_left_exit
end ActualHoferBishopCayleyTrueClosedLeftFirstExitRaw
