import CannasHarness.Chapter11HoferNativeBishopZeroDepthReflectedMovingObservation
import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleySmoothSigned
import CannasHarness.Chapter11HoferNativeBishopSameNonzeroJetHeightBelowCeiling
import CannasHarness.Chapter11HoferNativeBishopObservedHeightGapWithoutSeamChart

/-! An observation jet surviving at the seam forces true nonzero jets
arbitrarily close on the *vertical strictly-left ray of the same
limit*. Use the genuine smooth native strict-left equation, so those
fixed points have strict height deficits; these are not the vanishing
deficits at the moving zero-depth selected points. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold Bundle Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_reflected_origin_nonzero_observation_supplies_strict_left_vertical_height_gap
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {γ : ℝ} (hγ : 0<γ) (g : P→W)
    (hExact : EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
      (closedBall (0:P) γ∩nativeBishopClosedCayleyLeft))
    (hObs : ContDiffOn ℝ 1 (B.originFullActualObservation∘g) (ball (0:P) γ))
    (hLo : (1/16:ℝ)≤‖fderiv ℝ (B.originFullActualObservation∘g) (0:P)‖) :
    ∀ ε>0,∃ t∈Ioo (0:ℝ) ε,
      let x : P := (-t,0)
      x∈ball (0:P) γ∩nativeHoferCROpenLeft ∧
      (1/32:ℝ)<‖fderiv ℝ L.g x‖ ∧ 0<A-(L.g x).1 ∧
      ∃ e>0,∀ᶠ n in atTop,
        let k := σ (L.τ n)
        let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
        e≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (T x) := by
  let Ω := ball (0:P) γ
  let w := B.originFullActualObservation∘g
  let a := fun z=>(L.g z).1
  have hz₀ : (0:P)∈Ω := mem_ball_self hγ
  have hDC : ContinuousAt (fderiv ℝ w) (0:P) :=
    ((hObs.continuousOn_fderiv_of_isOpen isOpen_ball (by rfl)) _ hz₀).continuousAt
      (isOpen_ball.mem_nhds hz₀)
  have hNorm : (1/32:ℝ)<‖fderiv ℝ w (0:P)‖ := (by norm_num : (1/32:ℝ)<1/16).trans_le hLo
  have hN : {x : P | (1/32:ℝ)<‖fderiv ℝ w x‖}∈𝓝 (0:P) :=
    (continuous_norm.continuousAt.comp hDC).tendsto (Ioi_mem_nhds hNorm)
  obtain ⟨ρ,hρ,hR⟩ := Metric.mem_nhds_iff.mp hN
  intro ε hε
  let t := min γ (min ρ ε)/2
  have hMin : 0<min γ (min ρ ε) := lt_min hγ (lt_min hρ hε)
  have ht : 0<t := half_pos hMin
  have htγ : t<γ := (half_lt_self hMin).trans_le (min_le_left _ _)
  have htρ : t<ρ := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htε : t<ε := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let x : P := (-t,0)
  have hXn : ‖x‖=t := by
    change ‖(-t,(0:ℝ))‖=t
    rw [Prod.norm_def,Real.norm_eq_abs,abs_neg,abs_of_pos ht,norm_zero,max_eq_left ht.le]
  have hx : x∈Ω∩nativeHoferCROpenLeft :=
    ⟨mem_ball_zero_iff.mpr (hXn.symm ▸ htγ),show -t<0 from neg_neg_of_pos ht⟩
  have hxρ : x∈ball (0:P) ρ := mem_ball_zero_iff.mpr (hXn.symm ▸ htρ)
  have hObsX : (1/32:ℝ)<‖fderiv ℝ w x‖ := hR hxρ
  have hEq : L.g =ᶠ[𝓝 x] w := by
    filter_upwards [(isOpen_ball.inter native_hofer_CR_open_left_isOpen).mem_nhds hx] with y hy
    have h : B.originChart (g y)=L.trueOriginCayleyLimit y :=
      hExact ⟨ball_subset_closedBall hy.1,(show y.1<0 from hy.2).le⟩
    change L.g y=((B.originChart (g y)).1,j (B.originChart (g y)).2)
    rw [h]
    exact Prod.ext rfl (L.common_original_projection y).symm
  have hEqD : fderiv ℝ L.g x=fderiv ℝ w x := hEq.fderiv_eq
  have hLox : (1/32:ℝ)<‖fderiv ℝ L.g x‖ := by rw [hEqD]; exact hObsX
  obtain ⟨hg,hu,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  let V₀ := nativeHoferCROpenLeft
  let hV := native_hofer_CR_open_left_isOpen
  have hv : ContMDiffOn IP IE ∞ L.v V₀ := contMDiff_snd.comp_contMDiffOn hu
  have ha : ContDiffOn ℝ ∞ a V₀ := contDiff_fst.comp_contDiffOn hg
  have hVx := ((hv _ hx.2).contMDiffAt (hV.mem_nhds hx.2)).mdifferentiableAt (by simp)
  have hAx := ((ha _ hx.2).contDiffAt (hV.mem_nhds hx.2)).differentiableAt (by simp)
  have hJx := hj.mdifferentiableAt (x:=L.v x) (by simp)
  have hFull : ¬(fderiv ℝ a x=0 ∧ mfderiv IP IE L.v x=0) := by
    intro hBoth
    have hO := native_bishop_affine_observed_hasFDerivAt j L.v a x hJx hVx hAx
    have hG : (fun y=>(a y,j (L.v y)))=L.g := funext fun y=>Prod.ext rfl (L.common_original_projection y)
    rw [hG] at hO
    have hh := hO.fderiv
    rw [hBoth.1,hBoth.2,ContinuousLinearMap.comp_zero] at hh
    have he : fderiv ℝ L.g x=0 := hh.trans (by
      apply ContinuousLinearMap.ext
      intro y
      rfl)
    rw [he,norm_zero] at hLox
    norm_num at hLox
  have hTop (z : P) (hz : z∈V₀) : a z≤A :=
    L.actual_bounded_Cayley_same_original_height_le_fixed_seam hr hα hX hStrict z (show z.1<0 from hz).le
  have hGap : 0<A-a x := native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
    α hα X hX J L.v a hV hv ha hCR hStrict A x hx.2 hTop hFull
  let β := (A-a x)/2
  have hβ : 0<β := half_pos hGap
  have hβV : β<A-a x := half_lt_self hGap
  have hVx' : Tendsto (fun n=>let k := σ (L.τ n)
      F.boundaryHeight (k+S.tail)-F.height (k+S.tail)
        (nativeBishopSelectedDiskChart S.center S.scale r k x)) atTop (𝓝 (A-a x)) := by
    have hv' := (L.value_tend ‖x‖).tendsto_at ⟨mem_closedBall_zero_iff.mpr le_rfl,(show x.1<0 from hx.2).le⟩
    apply (((continuous_const.sub continuous_fst : Continuous (fun z : ℝ×V=>A-z.1)).tendsto _).comp hv').congr
    intro n
    let k := σ (L.τ n)
    let y := nativeBishopSelectedDiskChart S.center S.scale r k x
    change A-(F.height (k+S.tail) y-(F.boundaryHeight (k+S.tail)-A))=
      F.boundaryHeight (k+S.tail)-F.height (k+S.tail) y
    ring
  exact ⟨t,⟨ht,htε⟩,hx,hLox,hGap,β,hβ,(hVx'.eventually (Ioi_mem_nhds hβV)).mono (fun _ hn=>hn.le)⟩

end NativeBishopActualRegularOriginWindow

#print axioms NativeBishopActualRegularOriginWindow.actual_reflected_origin_nonzero_observation_supplies_strict_left_vertical_height_gap
end CannasHarness.Smooth.Ch11HoferNativeBubble
