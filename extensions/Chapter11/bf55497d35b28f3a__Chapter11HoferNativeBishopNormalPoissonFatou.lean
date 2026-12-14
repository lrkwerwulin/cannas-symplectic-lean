import CannasHarness.Chapter11HoferNativeExteriorKernelBoundaryConcentration
import CannasHarness.Chapter11HoferNativeBishopCayleyPoissonDepthMass

/-! Use the actual smooth exterior tests in the frozen original
round Dirichlet–Green identity. Their circle averages converge to
the true outward jet; their interior values converge pointwise to
the actual boundary kernel. Positive-source Fatou proves the lower
normal representation and weighted integrability, not equality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1750000
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn
local notation "l" => nativeCylinderPartial

private theorem native_hofer_positive_bochner_fatou_lower
    (μ : Measure P) (g : P→ℝ) (G : ℕ→P→ℝ) (a : ℝ)
    (hM : AEStronglyMeasurable g μ) (h0 : 0≤ᵐ[μ] g)
    (hI : ∀ n,Integrable (G n) μ) (hG0 : ∀ n,0≤ᵐ[μ] G n)
    (hPoint : ∀ᵐ y ∂μ,Tendsto (fun n=>G n y) atTop (𝓝 (g y)))
    (hMass : Tendsto (fun n=>∫ y,G n y ∂μ) atTop (𝓝 a)) :
    Integrable g μ ∧ (∫ y,g y ∂μ)≤a ∧ 0≤a := by
  let L := fun n y=>ENNReal.ofReal (G n y)
  have h0a : 0≤a := ge_of_tendsto hMass
    (Eventually.of_forall (fun n=>integral_nonneg_of_ae (hG0 n)))
  have hMeas (n : ℕ) : AEMeasurable (L n) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hI n).aestronglyMeasurable.aemeasurable
  have hLC : Tendsto (fun n=>∫⁻ y,L n y ∂μ) atTop (𝓝 (ENNReal.ofReal a)) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMass).congr
    intro n
    exact ofReal_integral_eq_lintegral_ofReal (hI n) (hG0 n)
  have hEq : (fun y=>ENNReal.ofReal (g y))=ᵐ[μ] fun y=>liminf (fun n=>L n y) atTop := by
    filter_upwards [hPoint] with y hy
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hy).liminf_eq.symm
  have hF : (∫⁻ y,ENNReal.ofReal (g y) ∂μ)≤ENNReal.ofReal a :=
    (lintegral_congr_ae hEq).trans_le ((lintegral_liminf_le' hMeas).trans_eq hLC.liminf_eq)
  have hJ : Integrable g μ :=
    ⟨hM,(hasFiniteIntegral_iff_ofReal h0).2 (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hJ,(ENNReal.ofReal_le_ofReal_iff h0a).mp ?_,h0a⟩
  rw [ofReal_integral_eq_lintegral_ofReal hJ h0]
  exact hF

theorem native_hofer_round_boundary_poisson_weight_continuousOn
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r) :
    ContinuousOn (nativeHoferRoundBoundaryPoissonWeight r p) (nativeHoferRoundDisk r) := by
  have hD : Continuous (fun y=>k*r*nativeHoferRadiusSq (y-p)) :=
    continuous_const.mul (native_hofer_radius_sq_continuous.comp (continuous_id.sub continuous_const))
  exact (continuous_const.sub native_hofer_radius_sq_continuous).continuousOn.div hD.continuousOn
    (fun y hy=>by
      intro h
      have hp' := native_hofer_round_boundary_poisson_weight_positive hr hp hy
      change 0<(r^2-nativeHoferRadiusSq y)/(k*r*nativeHoferRadiusSq (y-p)) at hp'
      rw [h,div_zero] at hp'
      exact (lt_irrefl (0:ℝ)) hp')

private theorem native_hofer_poisson_height_laplacian_continuousOn
    (a : P→ℝ) {U : Set P} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) :
    ContinuousOn (nativeCylinderLaplacian a) U := by
  have hl (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f U) (v : P) : ContDiffOn ℝ ∞ (l f v) U :=
    (hf.fderiv_of_isOpen hU (show (∞:ℕ∞ω)+1≤∞ by simp)).clm_apply contDiffOn_const
  exact ((hl (l a domainS) (hl a ha domainS) domainS).add
    (hl (l a domainT) (hl a ha domainT) domainT)).continuousOn

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- The lower bound and integrability on the original disk do not
require any concentration or regular seam. For every real round
boundary point these follow from the same true smooth Bishop disk. -/
theorem actual_native_bishop_original_disk_outward_poisson_fatou_lower
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (m : ℕ) (p : P) (hp : p∈nativeRoundBoundary r) :
    let H := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection m)
    let W := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*H y
    let D := nativeHoferOriginalOutwardHeightJet r (F.height m) p
    IntegrableOn W (nativeHoferRoundDisk r) volume ∧
      (∫ y in nativeHoferRoundDisk r,W y ∂volume)≤D ∧ 0≤D := by
  let H := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection m)
  let W := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*H y
  let a := F.height m
  let g := nativeHoferOriginalOutwardHeightJet r a
  let D := nativeHoferRoundDisk r
  let μ := (volume:Measure P).restrict D
  let Z := nativeHoferExteriorRadialPole p
  let G := fun n y=>(nativeHoferExteriorDiskTest (Z n) y/(k*r))*H y
  have hE (n : ℕ) : r<‖Z n‖ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp n
  have hU := F.isOpen_neighborhood m
  have hsubD : D⊆F.neighborhood m :=
    (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset m)
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  have hpU := F.roundClosed_subset m (show p∈nativeHoferRoundClosedDisk r from
    (show nativeHoferRadiusSq p=r^2 from hp).le)
  have hCg : ContinuousOn g (F.neighborhood m) :=
    ((F.height_smooth m).continuousOn_fderiv_of_isOpen hU
      (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))).clm_apply
      (continuous_id.const_smul (r⁻¹:ℝ)).continuousOn
  have hgc : Continuous (fun t=>g (nativeHoferCircle r t)) :=
    hCg.comp_continuous (native_hofer_real_circle_continuous r)
      (fun t=>F.roundClosed_subset m (native_hofer_circle_in_closed_disk r t))
  have hAt := (hCg p hpU).continuousAt (hU.mem_nhds hpU)
  have hLimit := native_hofer_exterior_kernel_boundary_limit hr hp g hAt hgc
  have hC₀ : 0<k*r := mul_pos native_hofer_turn_pos hr
  have h₁ (n : ℕ) :
      IntegrableOn (fun y=>nativeHoferExteriorDiskTest (Z n) y*H y) D volume ∧
      (∫ y in D,nativeHoferExteriorDiskTest (Z n) y*H y ∂volume)=
      (k*r)*(∫ t in (0:ℝ)..1,nativeHoferExteriorDiskTest (Z n) (nativeHoferCircle r t)*
        g (nativeHoferCircle r t)) := by
    let U := nativeHoferExteriorPoleDomain (Z n)
    have hs : nativeHoferRoundClosedDisk r⊆U := native_hofer_exterior_pole_avoids_closed_disk hr (hE n)
    exact actual_native_bishop_round_disk_dirichlet_green_for_smooth_harmonic_test
      F hr hα hX m (nativeHoferExteriorDiskTest (Z n)) (native_hofer_exterior_pole_domain_open (Z n))
      hs (native_hofer_exterior_disk_test_smooth (Z n))
      (fun y hy=>native_hofer_exterior_disk_test_true_laplacian_zero (Z n) y
        (hs (native_hofer_round_disk_subset_closed r hy)))
  have hEqG (n : ℕ) : G n=fun y=>(k*r)⁻¹*(nativeHoferExteriorDiskTest (Z n) y*H y) := by
    funext y
    dsimp [G]
    rw [div_eq_mul_inv]
    ring
  have hI (n : ℕ) : Integrable (G n) μ := by
    rw [hEqG n]
    exact (h₁ n).1.const_mul _
  have hIntEq (n : ℕ) :
      (∫ y,G n y ∂μ)=(∫ t in (0:ℝ)..1,nativeHoferExteriorDiskTest (Z n) (nativeHoferCircle r t)*
        g (nativeHoferCircle r t)) := by
    rw [hEqG n,integral_const_mul]
    change (k*r)⁻¹*(∫ y in D,nativeHoferExteriorDiskTest (Z n) y*H y ∂volume)=_
    rw [(h₁ n).2,←mul_assoc,inv_mul_cancel₀ hC₀.ne',one_mul]
  have hMass : Tendsto (fun n=>∫ y,G n y ∂μ) atTop (𝓝 (g p)) :=
    hLimit.congr (fun n=>(hIntEq n).symm)
  have hH0 : ∀ y∈D,0≤H y :=
    (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ m).2
  have hCH : ContinuousOn H D := by
    refine ((native_hofer_poisson_height_laplacian_continuousOn a hU (F.height_smooth m)).mono hsubD).congr ?_
    intro y hy
    exact (actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX m y hy).symm
  have hW : ContinuousOn W D := (native_hofer_round_boundary_poisson_weight_continuousOn hr hp).mul hCH
  have hW0 : 0≤ᵐ[μ] W := (ae_restrict_iff' hm).mpr (Eventually.of_forall
    (fun y hy=>mul_nonneg (native_hofer_round_boundary_poisson_weight_positive hr hp hy).le (hH0 y hy)))
  have hG0 (n : ℕ) : 0≤ᵐ[μ] G n := (ae_restrict_iff' hm).mpr (Eventually.of_forall
    (fun y hy=>mul_nonneg (div_nonneg
      (native_hofer_exterior_disk_test_positive_on_closed_disk hr (hE n)
        (native_hofer_round_disk_subset_closed r hy)).le hC₀.le) (hH0 y hy)))
  have hLim : ∀ᵐ y ∂μ,Tendsto (fun n=>G n y) atTop (𝓝 (W y)) :=
    (ae_restrict_iff' hm).mpr (Eventually.of_forall (fun y hy=>
      (native_hofer_exterior_disk_test_radial_pointwise_interior_limit hr hp hy).mul_const (H y)))
  exact native_hofer_positive_bochner_fatou_lower μ W G (g p)
    (hW.aestronglyMeasurable hm) hW0 hI hG0 hLim hMass

/-- Unlike the earlier conditional bridge, the weighted lower
representation and its integrability are now derived. The actual
positive horizontal mass on the same original depth block remains
an explicit hypothesis. -/
theorem actual_native_bishop_Cayley_original_mass_gives_outward_gap_unconditional_kernel
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0)
    {c cap ε : ℝ} (hc : 0<c) (hC : 0<cap) (hε : 0<ε) :
    let p := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
    let f := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection n)
    let A := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS
    let D := nativeHoferOriginalOutwardHeightJet r (F.height n) p
    let lower := (c*ε)/(k*cap^2)
    ε≤(∫ y in nativeHoferRoundSeamConcentrationBlock r (ρ n) c cap p,f y ∂volume) →
    lower/(ρ n)≤D ∧
      lower/(1+(nativeCayleyScale r (ρ n)*z.2)^2)≤A ∧
      ∀ B : ℝ,|nativeCayleyScale r (ρ n)*z.2|≤B→0<lower/(1+B^2) ∧ lower/(1+B^2)≤A := by
  let p := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
  have hp : p∈nativeRoundBoundary r := (actual_native_Cayley_seam_first_axis_is_positive_outward_unit
    hr (hρ n) (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) z hz).1
  have h := actual_native_bishop_original_disk_outward_poisson_fatou_lower F hr hα hX hJ n p hp
  exact actual_native_bishop_Cayley_original_depth_mass_gives_outward_gap F hr hα hX hJ
    b ρ hρ height n z hz hc hC hε h.1 h.2.1

#print axioms native_hofer_round_boundary_poisson_weight_continuousOn
#print axioms actual_native_bishop_original_disk_outward_poisson_fatou_lower
#print axioms actual_native_bishop_Cayley_original_mass_gives_outward_gap_unconditional_kernel
end CannasHarness.Smooth.Ch11HoferNativeBoundary
