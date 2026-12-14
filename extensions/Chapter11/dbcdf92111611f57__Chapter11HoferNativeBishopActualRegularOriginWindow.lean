import CannasHarness.Chapter11HoferNativeBishopObservedRegularWindowDerivative
import CannasHarness.Chapter11HoferNativeBishopActualPositiveDepthRegularOriginSeed
import CannasHarness.Chapter11HoferNativeBishopCayleySmoothAcrossOriginalSeam
import CannasHarness.Chapter11HoferNativeSmoothPulledBoundaryCoefficient

/-! The true original bounded-depth Cayley rows near the regular
origin. The chart is constructed at the actual filling limit.
The observation embedding supplies one closed half-window for all
late rows, then the chart chain rule controls their real derivatives.
No reflected limit or seam differentiability is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1420000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

def trueOriginCayleyRows (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (n : ℕ) (z : P) : ℝ×M :=
  let k := σ (L.τ n)
  let T := nativeBishopSelectedDiskChart S.center S.scale r k
  (F.height (k+S.tail) (T z)-(F.boundaryHeight (k+S.tail)-A),F.projection (k+S.tail) (T z))

def trueOriginCayleyFilling (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (n : ℕ) (z : P) : P :=
  let k := σ (L.τ n)
  F.filling (k+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r k z)

def trueOriginCayleyLimit (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (z : P) : ℝ×M :=
  ((L.g z).1,L.v z)

theorem trueOriginCayleyRows_smoothAt_of_closed_left
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (hr : 0<r)
    (n : ℕ) (z : P) (hz : z∈nativeBishopClosedCayleyLeft) :
    ContMDiffAt IP IC ∞ (L.trueOriginCayleyRows n) z := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  let u := nativeHoferBishopCayleyProjection G b ρ n
  let a := nativeHoferBishopCayleyFixedHeight G b ρ A n
  have hρ : ∀ n,0<ρ n := fun n=>S.scale_pos (k n)
  change ContMDiffAt IP IC ∞ (fun q=>(a q,u q)) z
  rcases lt_or_eq_of_le (show z.1≤0 from hz) with hLeft|hSeam
  · obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left G hr b ρ A hρ n
    have hN : {q : P|q.1≤0}∈𝓝 z := mem_of_superset
      (native_hofer_CR_open_left_isOpen.mem_nhds (show z∈nativeHoferCROpenLeft from hLeft))
      (fun q hq=>(show q.1<0 from hq).le)
    exact ((ha z hz).contDiffAt hN).contMDiffAt.prodMk ((hu z hz).contMDiffAt hN)
  · obtain ⟨U,hU,hzU,hu,ha,_⟩ :=
      actual_native_bishop_Cayley_smooth_across_true_seam_without_target_chart G hr b ρ hρ A n z hSeam
    exact ((ha z hzU).contDiffAt (hU.mem_nhds hzU)).contMDiffAt.prodMk
      ((hu z hzU).contMDiffAt (hU.mem_nhds hzU))

theorem trueOriginCayleyRows_signed_CR_open_left
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (n : ℕ) (z : P) (hz : z.1<0) :
    CylindricalCRAt α X (J (L.trueOriginCayleyRows n z).2)
      (fun q=>(L.trueOriginCayleyRows n q).2) (fun q=>(L.trueOriginCayleyRows n q).1) z := by
  let k := σ (L.τ n)
  exact actual_native_cayley_chart_interior_CR α X hX J hJJ _ _ (F.isOpen_neighborhood (k+S.tail))
    (F.projection_smooth (k+S.tail)) (F.height_smooth (k+S.tail)) hr (S.scale_pos k)
    (nativeCayleyRadialDir (S.center k)) (native_cayley_radial_dir_unit _)
    (F.boundaryHeight (k+S.tail)-A) (F.roundClosed_subset (k+S.tail)) (F.disk_CR (k+S.tail)) z hz

end NativeBishopActualBoundedDepthCayleyC0

structure NativeBishopActualRegularOriginWindow
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (U : Set P) where
  c : P
  c_mem : c∈K
  c_image : ι c=L.v 0
  c_regular : c∈nativeCharacteristicRegularPatch α ι U
  s : ℝ
  bound : ℝ
  δ : ℝ
  R : ℝ
  speed : ℝ
  s_pos : 0<s
  δ_pos : 0<δ
  δ_lt : δ<s
  R_pos : 0<R
  speed_pos : 0<speed
  chart : NativeHoferControlledOpenBallChart
    (nativeHoferActualSmoothAlignedChart α X J (ι c) ι A c)
    (nativeHoferChartAdaptedMatrix α X J (ι c) ι A c) s bound
  source_eq : (chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))).source=ball (0:W) s
  forward_smooth : let Q := chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))
    ContMDiffOn IW IC ∞ Q Q.source
  inverse_smooth : let Q := chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))
    ContMDiffOn IC IW ∞ Q.symm Q.target
  actual_slice : let Q := chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))
    ∀ w∈ball (0:P) s,Q (w,0)=(A,ι (c+w))
  operator_smooth : ContDiffOn ℝ ∞
    (chart.pulledOperator (nativeHoferAmbientCoordinateJ α X J (ι c))) (ball (0:W) s)
  operator_square : let C := chart.pulledOperator (nativeHoferAmbientCoordinateJ α X J (ι c))
    ∀ w∈ball (0:W) s,∀ v : W,C w (C w v)=-v
  operator_real : let C := chart.pulledOperator (nativeHoferAmbientCoordinateJ α X J (ι c))
    ∀ w∈ball (0:W) s,w.2=0→C w=nativeHoferBoundaryStandardJ
  limit_range : let Q := chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))
    ∀ z∈closedBall (0:P) R∩nativeBishopClosedCayleyLeft,
      L.trueOriginCayleyLimit z∈Q.target ∧ Q.symm (L.trueOriginCayleyLimit z)∈ball (0:W) δ
  eventual_original : let Q := chart.chart.trans (nativeHoferTargetExit (E:=E) (ι c))
    ∀ᶠ n in atTop,
      (∀ z∈closedBall (0:P) R∩nativeBishopClosedCayleyLeft,
        let y := L.trueOriginCayleyRows n
        y z∈Q.target ∧ Q.symm (y z)∈ball (0:W) δ ∧
        DifferentiableAt ℝ (Q.symm∘y) z ∧ ‖fderiv ℝ (Q.symm∘y) z‖≤speed) ∧
      (∀ z∈closedBall (0:P) R,z.1=0→
        let k := L.trueOriginCayleyFilling n z
        k∈K ∧ L.trueOriginCayleyRows n z=(A,ι k) ∧
        Q.symm (L.trueOriginCayleyRows n z)=(k-c,0))

variable [T2Space M] [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V]

theorem NativeBishopActualBoundedDepthCayleyC0.actual_positive_depth_true_regular_origin_window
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
    Nonempty (NativeBishopActualRegularOriginWindow L U) := by
  obtain ⟨c,hc,hEc,_,hReg,_⟩ := L.actual_same_positive_depth_origin_has_regular_filling_parameter
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd hU hK hKU hι hFill hImm
  let p := ι c
  let U₀ := U∩ι ⁻¹' (extChartAt IE p).source
  have hOpenS : IsOpen (extChartAt IE p).source := by
    rw [extChartAt_source]
    exact (chartAt E p).open_source
  have hU₀ : IsOpen U₀ := hι.continuousOn.isOpen_inter_preimage hU hOpenS
  have hMap : MapsTo ι U₀ (extChartAt IE p).source := fun _ hz=>hz.2
  have hR₀ : c∈nativeCharacteristicRegularPatch α ι U₀ :=
    ⟨⟨hReg.1,mem_extChartAt_source p⟩,hReg.2⟩
  have hImm₀ : ∀ q∈({c}:Set P),Injective (mfderiv IP IE ι q) := by
    intro q hq
    rw [mem_singleton_iff.mp hq]
    exact hImm c hc
  let G := nativeHoferTargetExit (E:=E) p
  let Cₐ := nativeHoferAmbientCoordinateJ α X J p
  have hAmb := actual_native_hofer_cylindrical_J_smooth_of_horizontal_action α hα X J p (hJs p)
  have hC₀ := actual_native_hofer_charted_disk_J_smooth_of_ambient α X J p ι A
    (hι.mono (show U₀⊆U from inter_subset_left)) hMap hAmb
  obtain ⟨s,a,_η,hs,_ha,_hη,hChart⟩ := actual_native_hofer_smooth_aligned_native_boundary_chart
    he α hα X hX J hJ hJJ p ι A hU₀ (hι.mono inter_subset_left) hMap hImm₀
    hC₀ isCompact_singleton (singleton_subset_iff.mpr hR₀)
  obtain ⟨q,hS,hF,hI,hR,_hB,_hC,hSq,hStd⟩ := hChart c (mem_singleton c)
  let Q := q.chart.trans G
  have hSlice (w : P) (hw : w∈ball 0 s) : Q (w,0)=(A,ι (c+w)) := (hR w hw).2.2.1
  have hCS : ContDiffOn ℝ ∞ (q.pulledOperator Cₐ) (ball (0:W) s) := by
    rw [←q.source_eq]
    exact actual_native_hofer_pulled_cylindrical_J_contDiffOn q α X J p hAmb (hS.trans q.source_eq.symm)
  have h0 : (0:W)∈Q.source := hS.symm ▸ mem_ball_self hs
  have hCenter : Q 0=(A,ι c) := by
    simpa only [Prod.mk_zero_zero,add_zero] using hSlice (0:P) (mem_ball_self hs)
  let k := fun n=>σ (L.τ n)
  let G₀ := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  have hρ : ∀ n,0<ρ n := fun n=>S.scale_pos (k n)
  obtain ⟨δ,hEx,hTrace⟩ := actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding
    G₀ hr b ρ hρ Q c A s hs hc hK (hι.continuousOn.mono hKU) hFill hS hSlice
  let y₀ := L.trueOriginCayleyLimit
  let y := L.trueOriginCayleyRows
  have hy₀ : Continuous y₀ :=
    L.observed_limit_Lipschitz.continuous.fst.prodMk L.native_limit_continuous
  have hp₀ : y₀ 0=Q 0 := by
    rw [hCenter]
    exact Prod.ext (L.same_seam 0 rfl).1 hEc.symm
  have hZero : (0:P)∈closedBall (0:P) 1∩nativeBishopClosedCayleyLeft :=
    ⟨mem_closedBall_self (by norm_num),show (0:ℝ)≤0 from le_rfl⟩
  have hT₀ : Tendsto (fun n=>((y n 0).1,j (y n 0).2)) atTop (𝓝 ((y₀ 0).1,j (y₀ 0).2)) := by
    rw [show ((y₀ (0:P)).1,j (y₀ (0:P)).2)=L.g 0 from
      Prod.ext rfl (L.common_original_projection 0)]
    exact (L.value_tend 1).tendsto_at hZero
  have hObs (n : ℕ) := actual_native_bishop_selected_cayley_observation_closes_left_row F hr j hj A S (k n)
  obtain ⟨R,hRP,hLim,hLate⟩ := actual_native_bishop_common_closed_left_window_from_observation
    j hEmb Q δ hEx.radius_pos h0 y y₀ hy₀ hp₀ hT₀ (fun n=>(hObs n).1)
  obtain ⟨C,hC,hCap⟩ := actual_native_bishop_compact_chart_coordinate_cap_from_observation j hj hInj
    Q hF hI (isCompact_closedBall (0:W) δ) hEx.inside_source
  refine ⟨⟨c,hc,hEc,hReg,s,a,δ,R,C*8,hs,hEx.radius_pos,hEx.radius_lt,hRP,mul_pos hC (by norm_num),
    q,hS,hF,hI,hSlice,hCS,(fun w hw=>hSq w (hS.symm ▸ hw)),(fun w hw h=> (hStd w (hS.symm ▸ hw) h).1),
    hLim,?_⟩⟩
  filter_upwards [hLate] with n hn
  constructor
  · intro z hz
    obtain ⟨hY,hN⟩ := hn z hz
    have hD := (L.trueOriginCayleyRows_smoothAt_of_closed_left hr n z hz.2).mdifferentiableAt (by simp)
    obtain ⟨hDer,hBound⟩ := hCap (y n) z hD hY (ball_subset_closedBall hN)
    exact ⟨hY,hN,hDer,hBound.trans
      (mul_le_mul_of_nonneg_left ((hObs n).2.1 z hz.2).2 hC.le)⟩
  · intro z hz hez
    obtain ⟨hY,hN⟩ := hn z ⟨hz,hez.le⟩
    obtain ⟨hk,_,_,hExact,hReal⟩ := hTrace n z hez hY (mem_ball_zero_iff.mp hN).le
    exact ⟨hk,hExact,hReal⟩

#print axioms NativeBishopActualBoundedDepthCayleyC0.trueOriginCayleyRows_smoothAt_of_closed_left
#print axioms NativeBishopActualBoundedDepthCayleyC0.trueOriginCayleyRows_signed_CR_open_left
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_positive_depth_true_regular_origin_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
