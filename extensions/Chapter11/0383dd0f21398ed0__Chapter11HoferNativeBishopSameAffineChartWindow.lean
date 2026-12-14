import CannasHarness.Chapter11HoferNativeBishopProjectedWhitneyChart

/-! One chart on a true fixed small window of the same observed
sequence, with common source and model-range buffers. There is no
new subsequence selection and no first-jet compactness estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod IR IE

structure NativeBishopActualProjectedC0Window
    (j : M→V) (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P)
    (g : P→ℝ×V) (x : P) where
  v : P→M
  continuous_v : Continuous v
  exact_v : ∀ q,j (v q)=(g q).2
  leftProjection : V→L[ℝ]E
  actual_leftInverse : leftProjection.comp (mfderiv IE IV j (v x))=ContinuousLinearMap.id ℝ E
  chart : OpenPartialHomeomorph (ℝ×M) (ℝ×E)
  smooth_forward : ContMDiffOn IC 𝓘(ℝ,ℝ×E) ∞ chart chart.source
  smooth_inverse : ContMDiffOn 𝓘(ℝ,ℝ×E) IC ∞ chart.symm chart.target
  exact_forward : ∀ y∈chart.source,chart y=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap leftProjection) ((y.1,j y.2)-g x)
  radius : ℝ
  buffer : ℝ
  radius_pos : 0<radius
  buffer_pos : 0<buffer
  anchor_source : ((g x).1,v x)∈chart.source
  anchor_coordinate : chart ((g x).1,v x)=0
  target_buffer : closedBall 0 buffer⊆chart.target
  limit_true_window : ∀ q∈closedBall x radius,((g q).1,v q)∈chart.source ∧
    chart ((g q).1,v q)∈closedBall 0 (buffer/2)
  same_true_windows : ∀ᶠ n in atTop,closedBall x radius⊆U n ∧
    ∀ q∈closedBall x radius,(a n q,u n q)∈chart.source ∧
      chart (a n q,u n q)∈closedBall 0 (buffer/2)
  actual_coordinate_value_limit : TendstoUniformlyOn
    (fun n q=>chart (a n q,u n q)) (fun q=>chart ((g q).1,v q)) atTop (closedBall x radius)

/-- Pull one true compact window and one true chart buffer from the
same sequence and same value limit, at an arbitrary original domain
point. The normalizing coordinate vector is never substituted for
the original curve. -/
theorem actual_native_bishop_same_affine_C0_forces_true_projected_chart_window
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P)
    (hU : ∀ L : ℝ,∀ᶠ n in atTop,closedBall (0:P) L⊆U n)
    (g : P→ℝ×V) (hLip : LipschitzWith (4:NNReal) g) (hRan : ∀ q,(g q).2∈range j)
    (hLim : ∀ L : ℝ,TendstoUniformlyOn (fun n q=>(a n q,j (u n q))) g atTop (closedBall (0:P) L))
    (x : P) :
    Nonempty (NativeBishopActualProjectedC0Window (E:=E) j u a U g x) := by
  obtain ⟨v,hv,hEq,_⟩ := native_hofer_whole_plane_C0_lift_original_manifold j hEmb u a g
    hLip.continuous hRan hLim
  let p := v x
  obtain ⟨L,Q,b,hb,hD,hp,hQ₀,hQ,hF,hI,hTarget⟩ :=
    actual_native_bishop_projected_Whitney_target_chart j hj p (hInj p)
  let T : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.subRight (g x).1).toOpenPartialHomeomorph
  let C := T.prod Q
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap L
  let A : ℝ×V→ℝ×E := fun y=>D (y-g x)
  let F := fun n q=>(a n q,j (u n q))
  let z₀ := (g x).1
  have hFwd : ContMDiffOn IC 𝓘(ℝ,ℝ×E) ∞ C C.source := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have h : ContDiff ℝ ∞ (fun t : ℝ=>t-z₀) := contDiff_id.sub contDiff_const
    exact h.contMDiff.contMDiffOn.prodMap hF
  have hInv : ContMDiffOn 𝓘(ℝ,ℝ×E) IC ∞ C.symm C.target := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have h : ContDiff ℝ ∞ (fun t : ℝ=>t+z₀) := contDiff_id.add contDiff_const
    exact h.contMDiff.contMDiffOn.prodMap hI
  have hc (y : ℝ×M) (hy : y∈C.source) : C y=A (y.1,j y.2) := by
    change (y.1-z₀,Q y.2)=_
    rw [hQ hy.2]
    change (y.1-z₀,L (j y.2)-L (j p))=(y.1-z₀,L (j y.2-(g x).2))
    rw [L.map_sub,hEq x]
  have hc₀ : (z₀,p)∈C.source := ⟨mem_univ _,hp⟩
  have hc₀' : C (z₀,p)=0 := by
    change (z₀-z₀,Q p)=(0,0)
    rw [sub_self,hQ₀]
  have hTar : closedBall (0:ℝ×E) b⊆C.target := by
    intro y hy
    refine ⟨mem_univ _,hTarget (mem_closedBall_zero_iff.mpr ?_)⟩
    exact (norm_snd_le y).trans (mem_closedBall_zero_iff.mp hy)
  obtain ⟨W,hW,hPre⟩ := hEmb.isInducing.isOpen_iff.mp Q.open_source
  have hWp : p∈j ⁻¹' W := hPre.symm ▸ hp
  have hW₀ : (g x).2∈W := by rw [←hEq x]; exact hWp
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW (g x).2 hW₀
  let ε := min δ (b/(2*(‖D‖+1)))
  have hε : 0<ε := lt_min hδ (by positivity)
  let γ := ε/16
  let B := closedBall x γ
  let R := ‖x‖+γ
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hSub : B⊆closedBall (0:P) R := by
    intro q hq
    have htri := dist_triangle q x (0:P)
    rw [dist_zero_right,dist_zero_right] at htri
    exact mem_closedBall_zero_iff.mpr (by
      have hdist := mem_closedBall.mp hq
      change dist q x≤γ at hdist
      dsimp [R]
      linarith)
  have hClose (t : ℝ×M) (ht : dist (t.1,j t.2) (g x)<ε) :
      t∈C.source ∧ C t∈closedBall (0:ℝ×E) (b/2) := by
    have hsnd : dist (j t.2) (g x).2≤dist (t.1,j t.2) (g x) := by
      rw [dist_eq_norm,dist_eq_norm]
      exact norm_snd_le ((t.1,j t.2)-g x)
    have hV : j t.2∈W :=
      hδW (mem_ball.mpr ((hsnd.trans_lt ht).trans_le (min_le_left _ _)))
    have hPre' : t.2∈j ⁻¹' W := hV
    have hSrc : t∈C.source := ⟨mem_univ _,hPre ▸ hPre'⟩
    refine ⟨hSrc,mem_closedBall_zero_iff.mpr ?_⟩
    rw [hc t hSrc]
    change ‖D ((t.1,j t.2)-g x)‖≤b/2
    have hn : ‖(t.1,j t.2)-g x‖≤ε := by simpa only [dist_eq_norm] using ht.le
    calc
      _≤‖D‖*‖(t.1,j t.2)-g x‖ := D.le_opNorm _
      _≤(‖D‖+1)*ε := mul_le_mul (le_add_of_nonneg_right zero_le_one) hn (norm_nonneg _) (by positivity)
      _≤(‖D‖+1)*(b/(2*(‖D‖+1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _=b/2 := by field_simp
  have hSmall (q : P) (hq : q∈B) : dist (g q) (g x)≤ε/4 := by
    have h := (lipschitzWith_iff_dist_le_mul.mp hLip) q x
    have hq' := mem_closedBall.mp hq
    change (dist q x)≤γ at hq'
    have h₁ : dist (g q) (g x)≤4*dist q x := by
      simpa only [NNReal.coe_ofNat] using h
    dsimp [γ] at hq'
    linarith
  have hLimit (q : P) (hq : q∈B) :
      ((g q).1,v q)∈C.source ∧ C ((g q).1,v q)∈closedBall (0:ℝ×E) (b/2) := by
    apply hClose
    rw [hEq q,Prod.mk.eta]
    exact (hSmall q hq).trans_lt (by linarith)
  have hCommon : ∀ᶠ n in atTop,B⊆U n ∧ ∀ q∈B,(a n q,u n q)∈C.source ∧
      C (a n q,u n q)∈closedBall (0:ℝ×E) (b/2) := by
    filter_upwards [hU R,Metric.tendstoUniformlyOn_iff.mp (hLim R) (ε/4) (by positivity)] with n hn hn'
    refine ⟨hSub.trans hn,fun q hq=>hClose (a n q,u n q) ?_⟩
    have h₁ := hn' q (hSub hq)
    rw [dist_comm] at h₁
    change dist (F n q) (g q)<ε/4 at h₁
    have h₂ := dist_triangle (F n q) (g q) (g x)
    change dist (F n q) (g x)<ε
    linarith [hSmall q hq]
  have hA : UniformContinuous A :=
    D.uniformContinuous.comp (uniformContinuous_id.sub uniformContinuous_const)
  have hProj : TendstoUniformlyOn (fun n=>A∘F n) (A∘g) atTop B :=
    hA.comp_tendstoUniformlyOn ((hLim R).mono hSub)
  have hCoord : TendstoUniformlyOn (fun n q=>C (a n q,u n q))
      (fun q=>C ((g q).1,v q)) atTop B := by
    have h' : TendstoUniformlyOn (fun n q=>C (a n q,u n q)) (A∘g) atTop B :=
      hProj.congr (hCommon.mono (fun n hn q hq=>(hc (a n q,u n q) (hn.2 q hq).1).symm))
    apply h'.congr_right
    intro q hq
    have h := hc ((g q).1,v q) (hLimit q hq).1
    rw [hEq q,Prod.mk.eta] at h
    exact h.symm
  exact ⟨⟨v,hv,hEq,L,hD,C,hFwd,hInv,hc,γ,b,hγ,hb,hc₀,hc₀',hTar,hLimit,hCommon,hCoord⟩⟩

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_global_C0_same_original_rows_chart_at_every_point
    [CompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop) :
    ∃ (τ : ℕ→ℕ) (g : P→ℝ×V),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      let u := fun n=>nativeBubbleProjection (F.projection (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n)))
      let a := fun n=>nativeBubbleCenteredHeight (F.height (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n)))
      let U := fun n=>nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r
      (g 0).1=0 ∧ (∀ q,(g q).2∈range j) ∧ LipschitzWith (4:NNReal) g ∧
      TendstoLocallyUniformly (fun n q=>(a n q,j (u n q))) g atTop ∧
      ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j u a U g x) := by
  obtain ⟨τ,g,hτ,hRows,hU,hZero,hRan,hLip,hLim,hLoc⟩ :=
    actual_native_bishop_far_affine_same_strict_rows_whole_plane_C0 F hr j hj S σ hσ hFar
  refine ⟨τ,g,hτ,hRows,hZero,hRan,hLip,hLoc,fun x=>?_⟩
  exact actual_native_bishop_same_affine_C0_forces_true_projected_chart_window j hj hEmb hInj
    (fun n=>nativeBubbleProjection (F.projection (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n))))
    (fun n=>nativeBubbleCenteredHeight (F.height (σ (τ n)+S.tail)) (S.center (σ (τ n))) (S.scale (σ (τ n))))
    (fun n=>nativeBubbleAffine (S.center (σ (τ n))) (S.scale (σ (τ n))) ⁻¹' nativeHoferRoundDisk r)
    hU g hLip hRan hLim x

#print axioms actual_native_bishop_same_affine_C0_forces_true_projected_chart_window
#print axioms actual_native_bishop_global_C0_same_original_rows_chart_at_every_point
end CannasHarness.Smooth.Ch11HoferNativeBubble
