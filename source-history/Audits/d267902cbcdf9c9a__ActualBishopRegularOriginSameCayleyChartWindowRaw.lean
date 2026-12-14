import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginWindow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem actual_original_bishop_same_rows_closed_left_chart_window_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (he : Module.finrank ℝ E=3) (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d)
    {U : Set P} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hι : ContMDiffOn IP IE ∞ ι U)
    (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p)) :
    let k := fun n=>σ (L.τ n)
    let T := fun n=>nativeCayleyDiskChart r (S.scale (k n)) (nativeCayleyRadialDir (S.center (k n)))
    let a := fun n z=>F.height (k n+S.tail) (T n z)-(F.boundaryHeight (k n+S.tail)-A)
    let u := fun n z=>F.projection (k n+S.tail) (T n z)
    let kF := fun n z=>F.filling (k n+S.tail) (T n z)
    ∃ c∈K,ι c=L.v 0 ∧ c∈nativeCharacteristicRegularPatch α ι U ∧
      ∃ (Q : OpenPartialHomeomorph W (ℝ×M)) (s δ R B : ℝ),
        0<δ ∧ δ<s ∧ 0<R ∧ 0<B ∧ Q.source=ball (0:W) s ∧
        (∀ z∈closedBall (0:P) R,z.1≤0→
          ((L.g z).1,L.v z)∈Q.target ∧ ‖Q.symm ((L.g z).1,L.v z)‖<δ) ∧
        ∀ᶠ n in atTop,
          (∀ z∈closedBall (0:P) R,z.1≤0→
            (a n z,u n z)∈Q.target ∧ ‖Q.symm (a n z,u n z)‖<δ ∧
            DifferentiableAt ℝ (fun q=>Q.symm (a n q,u n q)) z ∧
            ‖fderiv ℝ (fun q=>Q.symm (a n q,u n q)) z‖≤B) ∧
          (∀ z∈closedBall (0:P) R,z.1=0→kF n z∈K ∧ (a n z,u n z)=(A,ι (kF n z)) ∧
            Q.symm (a n z,u n z)=(kF n z-c,0)) := by
  obtain ⟨B⟩ := L.actual_positive_depth_true_regular_origin_window he hr hj hEmb hInj hα hX hJ hJJ hJs
    hStrict hd hU hK hKU hι hFill hImm
  let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
  refine ⟨B.c,B.c_mem,B.c_image,B.c_regular,Q,B.s,B.δ,B.R,B.speed,B.δ_pos,B.δ_lt,
    B.R_pos,B.speed_pos,B.source_eq,?_,?_⟩
  · intro z hz hL
    obtain ⟨hY,hB⟩ := B.limit_range z ⟨hz,hL⟩
    exact ⟨hY,mem_ball_zero_iff.mp hB⟩
  · filter_upwards [B.eventual_original] with n hn
    refine ⟨?_,hn.2⟩
    intro z hz hL
    obtain ⟨hY,hB,hD,hN⟩ := hn.1 z ⟨hz,hL⟩
    exact ⟨hY,mem_ball_zero_iff.mp hB,hD,hN⟩

#print axioms actual_original_bishop_same_rows_closed_left_chart_window_raw
