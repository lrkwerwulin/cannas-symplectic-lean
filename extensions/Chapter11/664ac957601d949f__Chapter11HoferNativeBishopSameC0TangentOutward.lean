import CannasHarness.Chapter11HoferNativeTrueTangentAnnulus
import CannasHarness.Chapter11HoferNativeBishopSameC0HeightDeficit

/-! Given a positive limit height deficit at the center of an actual
covered tangent disk, close the real logarithmic barrier on the
same sequence. The only limit regularity used here is C0. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1800000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem native_hofer_actual_left_point_tangent_center_at_same_ball
    (p x : P) (hp : p.1=0) (γ : ℝ) (hx : x∈ball p γ∩nativeHoferCROpenLeft) :
    let z : P := (0,x.2)
    let R := -x.1
    z∈ball p γ ∧ 0<R ∧ nativeHoferTangentDiskCenter z R=x := by
  let z : P := (0,x.2)
  have hd : dist z p≤dist x p := by
    rw [dist_eq_norm,dist_eq_norm]
    change max |(0:ℝ)-p.1| |x.2-p.2|≤max |x.1-p.1| |x.2-p.2|
    rw [hp,sub_zero,abs_zero,max_eq_right (abs_nonneg _)]
    exact le_max_right _ _
  refine ⟨hd.trans_lt hx.1,neg_pos.mpr (show x.1<0 from hx.2),?_⟩
  apply Prod.ext
  · change (0:ℝ)-(-x.1)=x.1
    rw [zero_sub,neg_neg]
  · rfl

theorem actual_native_bishop_same_Cayley_C0_positive_tangent_center_forces_original_normal_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (C : Set W) (hC : IsCompact C) (hCQ : C⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) {V : Set P} (hV : IsOpen V)
    (hgC : ContinuousOn g V) (hg : MapsTo g (V∩nativeHoferCROpenLeft) C)
    (hLim : TendstoUniformlyOn
      (fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (σ n)))
      g atTop (V∩nativeHoferCROpenLeft))
    (hCore : ∀ n x,x∈V∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) x,
        nativeHoferBishopCayleyProjection F b ρ (σ n) x)
      y∈Q.target ∧ Q.symm y∈C)
    (z : P) (hz : z.1=0) (R₀ : ℝ) (hR : 0<R₀)
    (hCenter : nativeHoferTangentDiskCenter z R₀∈V)
    (hPos : 0<height-(Q (g (nativeHoferTangentDiskCenter z R₀))).1) :
    ∃ ℓ>0,ℓ<R₀ ∧ ∃ m>0,
      nativeHoferTrueInnerRing z R₀ ℓ⊆V∩nativeHoferCROpenLeft ∧
      let η := 2*(m/nativeHoferRoundLogWidth R₀ ℓ)/R₀
      0<η ∧ ∀ᶠ n in atTop,
        let j := σ n
        let a := nativeHoferBishopCayleyFixedHeight F b ρ height j
        let p := nativeCayleyDiskChart r (ρ j) (nativeCayleyRadialDir (b j)) z
        (∀ x∈nativeHoferTrueInnerRing z R₀ ℓ,m≤nativeHoferBishopCayleyHeightDeficit F b ρ height j x) ∧
        η≤fderiv ℝ a z domainS ∧
        η/(ρ j)≤nativeHoferOriginalOutwardHeightJet r (F.height j) p := by
  let c := nativeHoferTangentDiskCenter z R₀
  let U := V∩nativeHoferCROpenLeft
  let w := fun n=>nativeHoferBishopCayleyHeightDeficit F b ρ height (σ n)
  let u := fun x=>height-(Q (g x)).1
  let a := fun j=>nativeHoferBishopCayleyFixedHeight F b ρ height j
  have hU : IsOpen U := hV.inter native_hofer_CR_open_left_isOpen
  have hc : c∈U := by
    refine ⟨hCenter,?_⟩
    change z.1-R₀<0
    rw [hz,zero_sub]
    exact neg_neg_of_pos hR
  have hu : ContinuousOn u U := continuousOn_const.sub
    ((Q.continuousOn.comp (hgC.mono inter_subset_left) (fun _ hy=>hCQ (hg hy))).fst)
  have hW : TendstoUniformlyOn w u atTop U :=
    actual_native_bishop_same_Cayley_chart_C0_deficit_converges F b ρ height Q C hC hCQ σ g
      inter_subset_right hg hLim hCore
  obtain ⟨ℓ,hℓ,hℓR,m,hm,hRing,hEach⟩ :=
    native_hofer_positive_C0_limit_at_true_center_gives_fixed_round_inner_circle w u hU hu hW c hc hPos R₀ hR
  let η := 2*(m/nativeHoferRoundLogWidth R₀ ℓ)/R₀
  have hη : 0<η := div_pos (mul_pos (by norm_num)
    (div_pos hm (native_hofer_round_log_width_pos R₀ ℓ hℓ hℓR))) hR
  refine ⟨ℓ,hℓ,hℓR,m,hm,hRing,hη,?_⟩
  filter_upwards [hEach] with n hn
  let j := σ n
  obtain ⟨hCont,hNon,hSmooth,hLap,hTrace⟩ :=
    actual_native_bishop_Cayley_height_deficit_geometry F hr hα hX hJ₂ hJ b ρ hρ height j
  obtain ⟨hZero,hd⟩ := hTrace z hz
  have hB :=
    (native_hofer_true_tangent_log_annulus_outward (w n) z hz R₀ ℓ m hℓ hℓR hm
      (-(fderiv ℝ (a j) z)) hCont hSmooth hNon hLap hn hZero hd).2
  have hScaled : η≤fderiv ℝ (a j) z domainS := by
    simpa only [neg_apply,neg_neg] using hB
  have hp := ((actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
    F hr b ρ hρ height j z hz).2 η).mp hScaled
  have hC' : η≤η*(1+(nativeCayleyScale r (ρ j)*z.2)^2) :=
    calc
      η=η*(1:ℝ) := (mul_one _).symm
      _≤_ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hη.le
  exact ⟨hn,hScaled,(div_le_div_of_nonneg_right hC' (hρ j).le).trans hp⟩

#print axioms native_hofer_actual_left_point_tangent_center_at_same_ball
#print axioms actual_native_bishop_same_Cayley_C0_positive_tangent_center_forces_original_normal_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
