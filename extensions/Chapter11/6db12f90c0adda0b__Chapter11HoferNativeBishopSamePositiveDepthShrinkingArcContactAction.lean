import CannasHarness.Chapter11HoferNativeBishopOriginalOrientedSeamArcAction

/-! The given positive-depth reflected limit supplies a genuinely
positive action on literal shrinking original Cayley seam arcs.
The real arc parameter is increasing in the boundary orientation.
Uniform height-jet convergence identifies its limiting signed mass.
No original nonconcentration or contradiction is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1580000
noncomputable section
open Set Filter Function Manifold Metric Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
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
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_shrinking_original_seam_arcs_positive_contact_action
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let Q := B.originChart
      let a := fun z=>(Q (g z)).1
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let ρ := fun n=>S.scale (m n)
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
      let c := fun n=>nativeHoferOriginalArcContactDensity α (F.projection (m n+S.tail)) (e n)
      let action := fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n+S.tail)) (e n) ε
      NativeHoferCRFixedWindowC1Limit (0:P) (R/128) (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>m n+S.tail) ∧
      EqOn (fun z=>Q (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ n,Injective (e n) ∧ MapsTo (e n) univ (nativeRoundBoundary r) ∧
        (∀ s∈Icc (-ε) ε,∀ t∈Icc (-ε) ε,dist (e n s) (e n t)≤4*ε*ρ n) ∧
        ∀ t : ℝ,let fac := nativeHoferCayleySeamNormalFactor r (ρ n) t
          0<fac ∧ HasDerivAt (e n)
            (fac • nativeHoferQuarterTurn (nativeHoferRoundOutwardUnit r (e n t))) t) ∧
      Tendsto action atTop (𝓝 (∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS)) ∧
      2*ε*η≤(∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS) ∧
      ∀ᶠ n in atTop,(∀ t∈Icc (-ε) ε,η≤c n t) ∧ 2*ε*η≤action n := by
  obtain ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,hNative,hExact,hA,hU,hCR,hT,hS,hSigned,hSplit,hConv,hOut,
    η₀,hη₀,hPos,hPre⟩ := B.actual_same_positive_depth_native_reflected_origin_outward_slope
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  let γ := R/128
  let Q := B.originChart
  let a := fun z=>(Q (g z)).1
  let b := fun z=>fderiv ℝ a z domainS
  let l := fun t : ℝ=>((0,t):P)
  let s := fun t=>b (l t)
  let k := fun n=>ψ n+n₀
  let m := fun n=>σ (L.τ (k n))
  let ρ := fun n=>S.scale (m n)
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
  let c := fun n=>nativeHoferOriginalArcContactDensity α (F.projection (m n+S.tail)) (e n)
  let sN := fun n t=>fderiv ℝ (fun z=>(L.trueOriginCayleyRows (k n) z).1) (l t) domainS
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγR : γ≤B.R := by dsimp [γ]; linarith
  have hA₁ : ContDiffOn ℝ 1 a (ball (0:P) γ) := (contMDiff_fst.comp_contMDiffOn hNative).contDiffOn
  have hb : ContinuousOn b (ball (0:P) γ) :=
    (hA₁.continuousOn_fderiv_of_isOpen isOpen_ball (by rfl)).clm_apply continuousOn_const
  let η := η₀/4
  have hη : 0<η := by dsimp [η]; positivity
  have hEta : 2*η<b (0:P) := by dsimp [η]; linarith
  obtain ⟨d,hd₀,hNear⟩ := Metric.mem_nhds_iff.mp
    (((hb (0:P) (mem_ball_self hγ)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hγ))).preimage_mem_nhds
      (Ioi_mem_nhds hEta))
  let ε := min (d/2) (γ/2)
  have hε : 0<ε := lt_min (half_pos hd₀) (half_pos hγ)
  have hεG : ε<γ := (min_le_right _ _).trans_lt (half_lt_self hγ)
  have hεD : ε<d := (min_le_left _ _).trans_lt (half_lt_self hd₀)
  let I := Icc (-ε) ε
  have hOrd : -ε≤ε := by linarith
  have hNorm (t : ℝ) (ht : t∈I) : ‖l t‖≤ε := by
    change ‖((0,t):P)‖≤ε
    rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs]
    exact abs_le.mpr ht
  have hL (t : ℝ) (ht : t∈I) : l t∈ball (0:P) γ∩nativeBishopClosedCayleyLeft :=
    ⟨mem_ball_zero_iff.mpr ((hNorm t ht).trans_lt hεG),show (0:ℝ)≤0 from le_rfl⟩
  have hSL (t : ℝ) (ht : t∈I) : 2*η<s t :=
    hNear (mem_ball_zero_iff.mpr ((hNorm t ht).trans_lt hεD))
  have hsC : ContinuousOn s I :=
    hb.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>(hL t ht).1)
  have hUni := B.actual_same_reflected_original_height_jets_tendstoUniformlyOn hr hX hJ hJJ hγR hG
  have hE := (ContinuousLinearMap.apply ℝ ℝ domainS).uniformContinuous.comp_tendstoUniformlyOn hUni
  have hsUni : TendstoUniformlyOn sN s atTop I :=
    (hE.comp l).mono hL
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (m n)
  have hρLim : Tendsto ρ atTop (𝓝 0) :=
    S.scale_zero.comp (show StrictMono m from fun _ _ h=>Nat.lt_of_add_lt_add_right (hOrig h)).tendsto_atTop
  have hArc (n : ℕ) :=
    actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr (hρ n)
      (nativeCayleyRadialDir (S.center (m n))) (native_cayley_radial_dir_unit _)
  have hID (n : ℕ) : Continuous (sN n) ∧ c n=sN n :=
    actual_native_bishop_original_arc_density_is_scaled_height_slope F hr hα hX hJJ
      (m n+S.tail) (S.center (m n)) (ρ n) (hρ n) A
  have hInt : Tendsto (fun n=>∫ t in -ε..ε,sN n t) atTop (𝓝 (∫ t in -ε..ε,s t)) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall (fun n=>(hID n).1.continuousOn))
    rwa [uIcc_of_le hOrd]
  have hIn (q : ℝ→ℝ) (hq : ContinuousOn q I) (hGe : ∀ t∈I,η≤q t) :
      2*ε*η≤∫ t in -ε..ε,q t := by
    have ha : IntervalIntegrable (fun _ : ℝ=>η) volume (-ε) ε := continuous_const.intervalIntegrable _ _
    have hb : IntervalIntegrable q volume (-ε) ε := hq.intervalIntegrable_of_Icc hOrd
    have hi := intervalIntegral.integral_mono_on hOrd ha hb hGe
    have he : (∫ _ : ℝ in -ε..ε,η)=2*ε*η := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    exact he ▸ hi
  refine ⟨R,hR,n₀,ψ,g,Dg,ε,hε,hεG,η,hη,hG,hOrig,hExact,hρLim,?_,?_,
    hIn s hsC (fun t ht=>by linarith [hSL t ht]),?_⟩
  · intro n
    refine ⟨(hArc n).1,(hArc n).2.1,?_,(hArc n).2.2.2⟩
    intro t ht q hq
    have hs : dist t q≤2*ε := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [ht.1,hq.2],by linarith [ht.2,hq.1]⟩
    exact ((hArc n).2.2.1 t q).trans
      ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0:ℝ)≤2) (hρ n).le)).trans_eq (by ring))
  · apply hInt.congr
    intro n
    change (∫ t in -ε..ε,sN n t)=∫ t in -ε..ε,c n t
    rw [(hID n).2]
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsUni η hη] with n hn
    have hC (t : ℝ) (ht : t∈I) : η≤c n t := by
      have he := hn t ht
      rw [Real.dist_eq,abs_lt] at he
      rw [(hID n).2]
      linarith [he.2,hSL t ht]
    exact ⟨hC,hIn (c n) (by rw [(hID n).2]; exact (hID n).1.continuousOn) hC⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_shrinking_original_seam_arcs_positive_contact_action
end CannasHarness.Smooth.Ch11HoferNativeBubble
