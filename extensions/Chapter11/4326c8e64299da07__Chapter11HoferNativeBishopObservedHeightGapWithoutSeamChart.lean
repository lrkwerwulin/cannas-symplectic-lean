import CannasHarness.Chapter11HoferNativeBishopActualBoundedDepthCayleyLimit

/-! An actual positive height deficit inside the same true half-plane
C⁰ limit already forces a positive outgoing derivative on a true seam
point of the original rows. No regular seam chart or C¹ limit is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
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
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem NativeBishopActualBoundedDepthCayleyC0.same_observed_height_gap_to_actual_seam_outward
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (x : P) (hx : x.1<0) (hGap : 0<a₀-(L.g x).1) :
    ∃ η>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      let z : P := (0,x.2)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      let a := fun q=>F.height (k+S.tail) (T q)-(F.boundaryHeight (k+S.tail)-a₀)
      η≤fderiv ℝ a z domainS ∧
      η/(S.scale k)≤nativeHoferOriginalOutwardHeightJet r (F.height (k+S.tail)) (T z) := by
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let b := S.center∘k
  let ρ := S.scale∘k
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  let z : P := (0,x.2)
  let R := -x.1
  have hR : 0<R := neg_pos.mpr hx
  have hCenter : nativeHoferTangentDiskCenter z R=x := by
    apply Prod.ext
    · change (0:ℝ)-(-x.1)=x.1
      rw [zero_sub,neg_neg]
    · rfl
  let H : ℝ := ‖x‖+1
  let U : Set P := ball (0:P) H∩nativeHoferCROpenLeft
  have hU : IsOpen U := isOpen_ball.inter native_hofer_CR_open_left_isOpen
  have hIn : x∈U := ⟨by simpa only [mem_ball,dist_zero_right,H] using
    (lt_add_of_pos_right ‖x‖ zero_lt_one : ‖x‖<‖x‖+1),hx⟩
  let a := nativeHoferBishopCayleyFixedHeight G b ρ a₀
  let w := nativeHoferBishopCayleyHeightDeficit G b ρ a₀
  let v := fun q=>a₀-(L.g q).1
  have hCont : Continuous v := continuous_const.sub L.observed_limit_Lipschitz.continuous.fst
  have hSub : U⊆closedBall (0:P) H∩nativeBishopClosedCayleyLeft :=
    fun q hq=>⟨ball_subset_closedBall hq.1,(show q.1<0 from hq.2).le⟩
  have hObs := (L.value_tend H).mono hSub
  have hOut : UniformContinuous (fun y : ℝ×V=>a₀-y.1) :=
    uniformContinuous_const.sub uniformContinuous_fst
  have hW : TendstoUniformlyOn w v atTop U := hOut.comp_tendstoUniformlyOn hObs
  have hz : z.1=0 := rfl
  obtain ⟨ℓ,hℓ,hℓR,m,hm,_,hEach⟩ :=
    native_hofer_positive_C0_limit_at_true_center_gives_fixed_round_inner_circle w v hU
      hCont.continuousOn hW x hIn hGap R hR
  let η := 2*(m/nativeHoferRoundLogWidth R ℓ)/R
  have hη : 0<η := div_pos (mul_pos (by norm_num)
    (div_pos hm (native_hofer_round_log_width_pos R ℓ hℓ hℓR))) hR
  refine ⟨η,hη,?_⟩
  filter_upwards [hEach] with n hn
  obtain ⟨hC,hNon,hSmooth,hLap,hTrace⟩ :=
    actual_native_bishop_Cayley_height_deficit_geometry G hr hα hX hJ₂ hJ b ρ hρ a₀ n
  obtain ⟨hZero,hD⟩ := hTrace z hz
  have hRing : ∀ q∈nativeHoferTrueInnerRing z R ℓ,m≤w n q := by
    intro q hq
    apply hn q
    change nativeHoferRadiusSq (q-nativeHoferTangentDiskCenter z R)=ℓ^2 at hq
    rwa [hCenter] at hq
  have hB :=
    (native_hofer_true_tangent_log_annulus_outward (w n) z hz R ℓ m hℓ hℓR hm
      (-(fderiv ℝ (a n) z)) hC hSmooth hNon hLap hRing hZero hD).2
  have hScale : η≤fderiv ℝ (a n) z domainS := by
    simpa only [neg_apply,neg_neg] using hB
  have hPhysical := ((actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
    G hr b ρ hρ a₀ n z hz).2 η).mp hScale
  have hM : η≤η*(1+(nativeCayleyScale r (ρ n)*z.2)^2) :=
    calc
      η=η*1 := (mul_one _).symm
      _≤η*(1+(nativeCayleyScale r (ρ n)*z.2)^2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hη.le
  exact ⟨hScale,(div_le_div_of_nonneg_right hM (hρ n).le).trans hPhysical⟩


/-- The absolute original positive center-height deficit, if supplied
on these same rows, yields the outward derivative on the true seam
origin rather than on a newly selected seam. It forces d>0. -/
theorem NativeBishopActualBoundedDepthCayleyC0.same_selected_height_gap_forces_origin_outward
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (ε : ℝ) (hε : 0<ε)
    (hOriginal : ∀ᶠ n in atTop,
      let k := σ (L.τ n)
      ε≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k)) :
    0<L.d ∧ ∃ η>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      let a := fun q=>F.height (k+S.tail) (T q)-(F.boundaryHeight (k+S.tail)-a₀)
      η≤fderiv ℝ a (0:P) domainS ∧
      η/(S.scale k)≤nativeHoferOriginalOutwardHeightJet r (F.height (k+S.tail)) (T 0) := by
  let x : P := (-L.d,0)
  let k := fun n=>σ (L.τ n)
  let a := fun n=>F.height (k n+S.tail) (S.center (k n))-(F.boundaryHeight (k n+S.tail)-a₀)
  have hCt : Continuous (fun y : ℝ×V=>a₀-y.1) := continuous_const.sub continuous_fst
  have hA : Tendsto (fun n=>a₀-a n) atTop (𝓝 (a₀-(L.g x).1)) :=
    (hCt.tendsto (L.g x)).comp L.actual_selected_values_tend
  have hGap : ε≤a₀-(L.g x).1 := ge_of_tendsto hA (hOriginal.mono fun n hn=>by
    change ε≤F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n)) at hn
    change ε≤a₀-a n
    dsimp only [a]
    linarith)
  have hd : 0<L.d := by
    by_contra! hd'
    have h0 : L.d=0 := le_antisymm hd' L.depth_nonneg
    have hx0 : x.1=0 := by change -L.d=0; rw [h0,neg_zero]
    linarith [(L.same_seam x hx0).1]
  refine ⟨hd,?_⟩
  exact L.same_observed_height_gap_to_actual_seam_outward hr hα hX hJ₂ hJ
    x (neg_neg_of_pos hd) (hε.trans_le hGap)

#print axioms NativeBishopActualBoundedDepthCayleyC0.same_selected_height_gap_forces_origin_outward
#print axioms NativeBishopActualBoundedDepthCayleyC0.same_observed_height_gap_to_actual_seam_outward
end CannasHarness.Smooth.Ch11HoferNativeBubble

