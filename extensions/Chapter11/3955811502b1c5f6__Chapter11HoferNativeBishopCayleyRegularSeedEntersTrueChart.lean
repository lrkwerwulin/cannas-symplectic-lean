import CannasHarness.Chapter11HoferNativeBishopCayleyCompactSeedExtraction

/-! For the same actual seed limit, a genuine aligned chart about
its actual regular filling point eventually contains the original
seam data, with its true real inverse tending to zero. Regularity is
a separate geometric premise for constructing that chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Metric Function Filter Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_seed_tends_to_true_real_chart_origin
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (height : ℝ) (σ : ℕ→ℕ) (c : P)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (Q : OpenPartialHomeomorph W (ℝ×M)) (s : ℝ) (hs : 0<s)
    (hSource : Q.source=ball (0:W) s)
    (hSlice : ∀ x∈ball (0:P) s,Q (x,0)=(height,ι (c+x))) :
    let k n := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
    let y n := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
      nativeHoferBishopCayleyProjection F b ρ (σ n) z)
    Tendsto (fun n=>Q.symm (y n)) atTop (𝓝 (0:W)) ∧
      ∀ d : ℝ,0<d→d≤s→∀ᶠ n in atTop,
        y n∈Q.target ∧ ‖Q.symm (y n)‖<d ∧ Q.symm (y n)=(k n-c,0) := by
  let k n := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
  let y n := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
    nativeHoferBishopCayleyProjection F b ρ (σ n) z)
  have hN : Tendsto k atTop (𝓝 c) := tendsto_nhds_of_tendsto_nhdsWithin hLim
  have hLocal (n : ℕ) (h : k n-c∈ball (0:P) s) :
      y n∈Q.target ∧ Q.symm (y n)=(k n-c,0) := by
    have hPair : (k n-c,0)∈Q.source := by
      rw [hSource,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.mp h
    have hY : y n=(height,ι (k n)) :=
      (actual_native_bishop_Cayley_filling_seed_is_original_native_trace F hr b ρ hρ z hz height (σ n)).2
    have hQ : Q (k n-c,0)=y n :=
      (hSlice _ h).trans ((congrArg (fun x=>(height,ι x)) (by abel : c+(k n-c)=k n)).trans hY.symm)
    exact ⟨hQ ▸ Q.map_source hPair,hQ ▸ Q.left_inv hPair⟩
  have hEventually (d : ℝ) (hd : 0<d) (hds : d≤s) :
      ∀ᶠ n in atTop,y n∈Q.target ∧ ‖Q.symm (y n)‖<d ∧ Q.symm (y n)=(k n-c,0) := by
    filter_upwards [hN.eventually (Metric.ball_mem_nhds c hd)] with n hn
    have hB : ‖k n-c‖<d := by rw [←dist_eq_norm]; exact mem_ball.mp hn
    obtain ⟨hy,hEq⟩ := hLocal n (mem_ball_zero_iff.mpr (hB.trans_le hds))
    refine ⟨hy,?_,hEq⟩
    rw [hEq,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact hB
  have hCoord : Tendsto (fun n=>(k n-c,(0:P))) atTop (𝓝 (0:W)) := by
    simpa only [sub_self,Prod.mk_zero_zero] using
      (hN.sub (tendsto_const_nhds (x:=c))).prodMk_nhds (tendsto_const_nhds (x:=(0:P)))
  refine ⟨hCoord.congr' ?_,hEventually⟩
  filter_upwards [hEventually s hs le_rfl] with n hn
  exact hn.2.2.symm

theorem actual_native_bishop_Cayley_regular_seed_has_aligned_excluding_chart
    [T2Space M] [FiniteDimensional ℝ E] (he : Module.finrank ℝ E=3)
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (σ : ℕ→ℕ) (c : P)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (hc : c∈K) (hK : IsCompact K) (hEmb : InjOn ι K) (hιK : ContinuousOn ι K)
    (anchor : M) (height : ℝ) {U : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hImm : Injective (mfderiv IP IE ι c)) (hReg : c∈nativeCharacteristicRegularPatch α ι U)
    (hAmb : ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α X J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source) :
    let k n := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
    let y n := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
      nativeHoferBishopCayleyProjection F b ρ (σ n) z)
    ∃ s a δ : ℝ,0<s ∧ 0<a ∧
      ∃ q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height c)
          (nativeHoferChartAdaptedMatrix α X J anchor ι height c) s a,
      let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      Q.source=ball (0:W) s ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
      (∀ x∈ball (0:P) s,Q (x,0)=(height,ι (c+x))) ∧
      NativeHoferCompactFillingExclusion Q ι K c height s δ ∧
      Tendsto (fun n=>Q.symm (y n)) atTop (𝓝 (0:W)) ∧
      ∀ d : ℝ,0<d→d<δ→∀ᶠ n in atTop,
        y n∈Q.target ∧ ‖Q.symm (y n)‖<d ∧ Q.symm (y n)=(k n-c,0) := by
  have hImm' : ∀ p∈({c}:Set P),Injective (mfderiv IP IE ι p) := by
    intro p hp
    rw [mem_singleton_iff.mp hp]
    exact hImm
  have hJc := actual_native_hofer_charted_disk_J_smooth_of_ambient α X J anchor ι height hι hMap hAmb
  obtain ⟨s,a,_η,hs,ha,_,hC⟩ := actual_native_hofer_smooth_aligned_native_boundary_chart he α hα
    X hX J hJ₀ hJ₂ anchor ι height hU hι hMap hImm' hJc isCompact_singleton (singleton_subset_iff.mpr hReg)
  obtain ⟨q,hS,hFor,hBack,hSl,_,_,_,_⟩ := hC c (mem_singleton c)
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  have hSlice (v : P) (hv : v∈ball (0:P) s) : Q (v,0)=(height,ι (c+v)) := (hSl v hv).2.2.1
  obtain ⟨δ,hEx,_⟩ := actual_native_bishop_Cayley_compact_filling_buffer_from_its_embedding F hr
    b ρ hρ Q c height s hs hc hK hιK hEmb hS hSlice
  obtain ⟨hZero,hEv⟩ := actual_native_bishop_Cayley_seed_tends_to_true_real_chart_origin F hr
    b ρ hρ z hz height σ c hLim Q s hs hS hSlice
  exact ⟨s,a,δ,hs,ha,q,hS,hFor,hBack,hSlice,hEx,hZero,
    fun d hd hδ=>hEv d hd (hδ.le.trans hEx.radius_lt.le)⟩

#print axioms actual_native_bishop_Cayley_seed_tends_to_true_real_chart_origin
#print axioms actual_native_bishop_Cayley_regular_seed_has_aligned_excluding_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
