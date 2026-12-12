import CannasHarness.Chapter11HoferNativeCRScalarL2Pairing

/-! For the same true vector quotient, its actual C¹ localization
converges in scalar pairings to the localized first derivative.
A common source derivative bound on the convex region gives the
dominating integrable constant on the original rectangle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14400000
set_option synthInstance.maxHeartbeats 700000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

private theorem native_hofer_CR_shift_quotient_norm_le
    (f : P→W) {U : Set P} (hC : Convex ℝ U) (hf : ∀ z∈U,DifferentiableAt ℝ f z)
    {M : ℝ} (hD : ∀ z∈U,‖fderiv ℝ f z‖≤M) (e : P) (h : ℝ) (hh : h≠0) (z : P)
    (hz : z∈nativeHoferCRShiftPairDomain U e h) :
    ‖nativeHoferCRVectorDifference f e h z‖≤M*‖e‖ := by
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le hf hD hC hz.1 hz.2
  rw [show z+h • e-z=h • e by abel] at ha
  rw [nativeHoferCRVectorDifference,norm_smul,norm_inv]
  calc
    _ ≤ ‖h‖⁻¹*(M*‖h • e‖) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (norm_nonneg _))
    _ = M*‖e‖ := by rw [norm_smul]; field_simp [norm_ne_zero_iff.mpr hh]

theorem native_hofer_CR_scalar_cutoff_difference_pairing_tendsto
    (χ : P→ℝ) (hχ : Continuous χ) (f : P→W) {U : Set P} (hU : IsOpen U) (hCv : Convex ℝ U)
    (hf : ContDiffOn ℝ 1 f U) {M : ℝ} (hM : 0≤M) (hD : ∀ z∈U,‖fderiv ℝ f z‖≤M)
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (ℓ : W→L[ℝ]ℝ) (e : P) (g : P→ℝ) (hg : ContinuousOn g (nativeHoferCRClosedRectangle a b c d))
    (h : ℕ→ℝ) (hT : Tendsto h atTop (𝓝 0)) (hNe : ∀ n,h n≠0)
    (hPair : ∀ n, nativeHoferCRClosedRectangle a b c d⊆nativeHoferCRShiftPairDomain U e (h n)) :
    Tendsto (fun n=>∫ z,ℓ (χ z • nativeHoferCRVectorDifference f e (h n) z)*g z
        ∂nativeHoferCRRectMeasure a b c d) atTop
      (𝓝 (∫ z,ℓ (χ z • (fderiv ℝ f z e))*g z ∂nativeHoferCRRectMeasure a b c d)) := by
  let R := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  let F (n : ℕ) (z : P) : ℝ := ℓ (χ z • nativeHoferCRVectorDifference f e (h n) z)*g z
  let G (z : P) : ℝ := ℓ (χ z • (fderiv ℝ f z e))*g z
  have hK : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨l,hL⟩ := hK.bddAbove_image hχ.norm.continuousOn
  obtain ⟨n,hN⟩ := hK.bddAbove_image hg.norm
  let L := max l 0
  let N := max n 0
  let B := (‖ℓ‖*(L*(M*‖e‖)))*N
  have hF (z : P) (hz : z∈U) : DifferentiableAt ℝ f z :=
    ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  change Tendsto (fun n=>∫ z,F n z ∂μ) atTop (𝓝 (∫ z,G z ∂μ))
  refine tendsto_integral_of_dominated_convergence (fun _=>B) ?_ ?_ ?_ ?_
  · intro n
    have hQ : ContinuousOn (nativeHoferCRVectorDifference f e (h n)) R :=
      (native_hofer_CR_vector_difference_C1 f hf e (h n)).continuousOn.mono (hPair n)
    have hc : ContinuousOn (F n) R :=
      (ℓ.continuous.comp_continuousOn (hχ.continuousOn.smul hQ)).mul hg
    exact (native_hofer_CR_rectangle_integrable a b c d _ hc).aestronglyMeasurable
  · exact native_hofer_CR_rectangle_integrable a b c d _ continuousOn_const
  · intro k
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hzr
    have hz : z∈R := native_hofer_CR_rectangle_subset_closed a b c d hzr
    have hχz : ‖χ z‖≤L := (hL (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    have hgz : ‖g z‖≤N := (hN (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    let q := nativeHoferCRVectorDifference f e (h k) z
    have hq : ‖q‖≤M*‖e‖ := native_hofer_CR_shift_quotient_norm_le f hCv hF hD e (h k) (hNe k) z (hPair k hz)
    have hVal : ‖ℓ (χ z • q)‖≤‖ℓ‖*(L*(M*‖e‖)) := by
      refine (ℓ.le_opNorm (χ z • q)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ℓ))
      rw [norm_smul]
      exact mul_le_mul hχz hq (norm_nonneg q) (le_max_right _ _)
    change ‖ℓ (χ z • q)*g z‖≤B
    rw [norm_mul]
    exact mul_le_mul hVal hgz (norm_nonneg _) (mul_nonneg (norm_nonneg ℓ)
      (mul_nonneg (le_max_right _ _) (mul_nonneg hM (norm_nonneg e))))
  · filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hzr
    have hz : z∈R := native_hofer_CR_rectangle_subset_closed a b c d hzr
    let u := fun x=>ℓ (f x)
    have hu : HasFDerivAt u (ℓ.comp (fderiv ℝ f z)) z :=
      ℓ.hasFDerivAt.comp z (hF z (hRect hz)).hasFDerivAt
    have hQL : (fun n=>nativeHoferCRDifferenceQuotient u e (h n) z) =
        fun n=>ℓ (nativeHoferCRVectorDifference f e (h n) z) := by
      funext n
      simp only [nativeHoferCRDifferenceQuotient,nativeHoferCRTranslatedDifference,
        nativeHoferCRVectorDifference,map_smul,map_sub,smul_eq_mul,u]
    have hSlope := native_hofer_CR_difference_quotient_tendsto u e z hu.differentiableAt h hT hNe
    rw [hQL,hu.fderiv] at hSlope
    have ht := ((tendsto_const_nhds (x:=χ z)).mul hSlope).mul (tendsto_const_nhds (x:=g z))
    simpa only [F,G,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply] using ht
#print axioms native_hofer_CR_scalar_cutoff_difference_pairing_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBoundary
