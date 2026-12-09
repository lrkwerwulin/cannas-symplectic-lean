import CannasHarness.CodexAIGCChapter30NativePolarJacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual Bochner annulus integral of the real radial cutoff correction
in the complex one-dimensional signed weight model. A negligible slit
is removed using the pinned polar-coordinate change of variables. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

noncomputable section
open scoped Interval Topology ContDiff Manifold
open Set Filter MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeCutoffStokes

/-- The actual open annulus between the radii ε and 2ε. -/
def nativeComplexAnnulus (ε : ℝ) : Set ℂ := norm ⁻¹' Ioo ε (2*ε)

def nativePolarAnnulusRect (ε : ℝ) : Set (ℝ × ℝ) :=
  Ioo ε (2*ε) ×ˢ Ioo (-Real.pi) Real.pi

theorem nativeComplexSlit_ae_univ : Complex.polarCoord.source =ᵐ[volume] (univ : Set ℂ) := by
  have h : ∀ᵐ q : ℝ × ℝ ∂volume, q ∈ polarCoord.source := by
    filter_upwards [polarCoord_source_ae_eq_univ] with q hq
    change (q ∈ polarCoord.source) = (q ∈ (univ : Set (ℝ × ℝ))) at hq
    exact Eq.mpr hq (mem_univ q)
  have H := (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually h)
  have hC : ∀ᵐ z : ℂ ∂volume, z ∈ Complex.polarCoord.source := H
  filter_upwards [hC] with z hz
  change (z ∈ Complex.polarCoord.source) = (z ∈ (univ : Set ℂ))
  exact propext ⟨fun _ => mem_univ z, fun _ => hz⟩

theorem nativeComplexAnnulus_slit_ae (ε : ℝ) :
    (nativeComplexAnnulus ε ∩ Complex.polarCoord.source : Set ℂ) =ᵐ[volume]
      nativeComplexAnnulus ε := by
  filter_upwards [nativeComplexSlit_ae_univ] with z hz
  change (z ∈ Complex.polarCoord.source) = (z ∈ (univ : Set ℂ)) at hz
  have h := Eq.mpr hz (mem_univ z)
  change (z ∈ nativeComplexAnnulus ε ∧ z ∈ Complex.polarCoord.source) =
    (z ∈ nativeComplexAnnulus ε)
  exact propext ⟨And.left,fun h' => ⟨h',h⟩⟩

theorem nativeComplexAnnulus_polarImage {ε : ℝ} (hε : 0 < ε) :
    Complex.polarCoord.symm '' nativePolarAnnulusRect ε =
      nativeComplexAnnulus ε ∩ Complex.polarCoord.source := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hpos : 0 < q.1 := lt_trans hε hq.1.1
    have htar : q ∈ Complex.polarCoord.target := ⟨hpos,hq.2⟩
    refine ⟨?_, Complex.polarCoord.map_target htar⟩
    change ‖Complex.polarCoord.symm q‖ ∈ Ioo ε (2*ε)
    rw [Complex.norm_polarCoord_symm, abs_of_pos hpos]
    exact hq.1
  · rintro ⟨hz,hsrc⟩
    refine ⟨Complex.polarCoord z, ?_, Complex.polarCoord.left_inv hsrc⟩
    have ht := Complex.polarCoord.map_source hsrc
    have hr : (Complex.polarCoord z).1 = ‖z‖ := by rw [Complex.polarCoord_apply]
    exact ⟨by rwa [hr], ht.2⟩

/-- Genuine change of variables on the annulus. No integrability assumptions
are necessary for this equality of the Bochner integrals. -/
theorem nativeComplexAnnulus_polarIntegral {ε : ℝ} (hε : 0 < ε) (f : ℂ → ℝ) :
    (∫ z in nativeComplexAnnulus ε, f z) =
      ∫ q in nativePolarAnnulusRect ε, q.1 * f (Complex.polarCoord.symm q) := by
  let A := nativeComplexAnnulus ε
  let B := nativePolarAnnulusRect ε
  let g := A.indicator f
  let F : ℝ × ℝ → ℝ := fun q => q.1 * f (Complex.polarCoord.symm q)
  have hA : MeasurableSet A := measurableSet_Ioo.preimage continuous_norm.measurable
  have hB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hb : B ⊆ polarCoord.target := by
    rintro ⟨r,t⟩ ⟨hr,ht⟩
    exact ⟨lt_trans hε hr.1,ht⟩
  have he : ∀ q ∈ polarCoord.target, q.1 • g (Complex.polarCoord.symm q) =
      B.indicator F q := by
    intro q hq
    have hpos : 0 < q.1 := hq.1
    have hmem : Complex.polarCoord.symm q ∈ A ↔ q ∈ B := by
      change ‖Complex.polarCoord.symm q‖ ∈ Ioo ε (2*ε) ↔
        q ∈ Ioo ε (2*ε) ×ˢ Ioo (-Real.pi) Real.pi
      rw [Complex.norm_polarCoord_symm, abs_of_pos hpos]
      exact ⟨fun h => ⟨h,hq.2⟩,fun h => h.1⟩
    by_cases hq' : q ∈ B
    · rw [show g = A.indicator f from rfl, indicator_of_mem (hmem.mpr hq'),
        indicator_of_mem hq']
      rfl
    · rw [show g = A.indicator f from rfl, indicator_of_notMem (fun h => hq' (hmem.mp h)),
        indicator_of_notMem hq', smul_zero]
  change (∫ z in A, f z) = ∫ q in B, F q
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm g]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet he, setIntegral_indicator hB,
    inter_eq_right.mpr hb]

private theorem nativeAngular_period (w : ℤ) (μ : ℂ → ℝ) (r : ℝ) :
    (∫ t in Ioo (-Real.pi) Real.pi, -(μ (nativeWeightBoundary r t))/(w:ℝ)) =
      nativeWeightResidueProfile w μ r := by
  let g : ℝ → ℝ := fun t => -(μ (nativeWeightBoundary r t))/(w:ℝ)
  have hp : Function.Periodic g (2*Real.pi) := by
    intro t
    have he := congrArg (fun z : Circle => (r:ℂ)*(z:ℂ)) (Circle.exp_add_two_pi t)
    change nativeWeightBoundary r (t+2*Real.pi) = nativeWeightBoundary r t at he
    change -(μ (nativeWeightBoundary r (t+2*Real.pi)))/(w:ℝ) = _
    rw [he]
  change (∫ t in Ioo (-Real.pi) Real.pi, g t) = _
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have H := hp.intervalIntegral_add_eq (-Real.pi) 0
  change (∫ t in (-Real.pi)..Real.pi, g t) = ∫ t in (0:ℝ)..(2*Real.pi), g t
  simpa only [show -Real.pi+2*Real.pi=Real.pi by ring, zero_add] using H

private theorem nativeRadialAngular_fubini {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (μ : ℂ → ℝ) (hμ : Continuous μ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ p in nativePolarAnnulusRect ε,
      deriv φ p.1 * (-(μ (nativeWeightBoundary p.1 p.2))/(w:ℝ))) =
      ∫ r in ε..2*ε, deriv φ r * nativeWeightResidueProfile w μ r := by
  let F : ℝ × ℝ → ℝ := fun p =>
    deriv φ p.1 * (-(μ (nativeWeightBoundary p.1 p.2))/(w:ℝ))
  have hE : Continuous (fun t : ℝ => (Circle.exp t : ℂ)) :=
    (CannasHarness.Delzant.Ch29Hirzebruch.hirzCircleCoe_contMDiff.comp
      (contMDiff_circleExp (m := ∞))).continuous
  have hB : Continuous (fun p : ℝ × ℝ => nativeWeightBoundary p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hE.comp continuous_snd)
  have hf : Continuous F :=
    ((hφ.continuous_deriv (by simp)).comp continuous_fst).mul (((hμ.comp hB).neg).div_const _)
  have hi : IntegrableOn F (nativePolarAnnulusRect ε) (volume : Measure (ℝ × ℝ)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ p in Ioo ε (2*ε) ×ˢ Ioo (-Real.pi) Real.pi, F p) = _
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    setIntegral_prod F hi, intervalIntegral.integral_of_le (by linarith : ε ≤ 2*ε),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  change (∫ t in Ioo (-Real.pi) Real.pi, deriv φ r * (-(μ (nativeWeightBoundary r t))/(w:ℝ))) = _
  rw [integral_const_mul, nativeAngular_period]

/-- The correction on the actual punctured complex line. -/
def nativePlaneRadialCorrection (w : ℤ)
    (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (φ : ℝ → ℝ) : Form ℂ (NativeLinearWeightMoving w) 2 :=
  nativeWedgeOne (nativeCutoffDifferential (E := ℂ) (nativeWeightRadialCutoff w φ))
    (nativeWeightFirstPrimitive w θ μ)

/-- Exact actual complex-plane area integral of the positively oriented
Cartesian coefficient, not merely the radial limit kernel. -/
theorem nativePlaneRadialCorrection_annulus {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (hμ : Continuous μ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ z in nativeComplexAnnulus ε,
      nativePlaneCartesianCoefficient (nativePlaneRadialCorrection w θ μ φ) z) =
      ∫ r in ε..2*ε, deriv φ r * nativeWeightResidueProfile w μ r := by
  rw [nativeComplexAnnulus_polarIntegral hε]
  calc
    _ = ∫ p in nativePolarAnnulusRect ε,
        deriv φ p.1 * (-(μ (nativeWeightBoundary p.1 p.2))/(w:ℝ)) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      let q : nativePositivePolarParams := ⟨p, lt_trans hε hp.1.1⟩
      have A := nativeWeightPolar_eval₂_cartesian hw (nativePlaneRadialCorrection w θ μ φ) q
      have B := nativeWeightPolar_cutoffCorrection w hw φ hφ θ μ q
      exact A.symm.trans B
    _ = _ := nativeRadialAngular_fubini hε w μ hμ φ hφ

theorem nativeScaledRadialDerivative (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (ε r : ℝ) :
    deriv (fun x : ℝ => φ (x/ε)) r = deriv φ (r/ε)*ε⁻¹ := by
  have hq := ((hφ.differentiable (by simp) (r/ε)).hasDerivAt.comp r
    ((hasDerivAt_id' r).div_const ε)).deriv
  change deriv (φ ∘ (fun x : ℝ => x / ε)) r = _
  simpa only [one_div] using hq

/-- The exact annulus object uses the positive scale ε, while the scalar
kernel is defined for all ε to state the one-sided limit. -/
theorem nativePlaneRadialCorrection_scaled_annulus {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (hμ : Continuous μ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ z in nativeComplexAnnulus ε,
      nativePlaneCartesianCoefficient (nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))) z) =
      nativeWeightedAnnulusKernel w μ φ ε := by
  let ψ : ℝ → ℝ := fun r => φ (r/ε)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.div_const _)
  rw [nativePlaneRadialCorrection_annulus hε w hw θ μ hμ ψ hψ]
  unfold nativeWeightedAnnulusKernel
  apply intervalIntegral.integral_congr
  intro r _
  have H : deriv ψ r = deriv φ (r/ε)*ε⁻¹ := nativeScaledRadialDerivative φ hφ ε r
  change deriv ψ r * nativeWeightResidueProfile w μ r =
    ε⁻¹ * deriv φ (r/ε) * nativeWeightResidueProfile w μ r
  rw [H, mul_comm (deriv φ (r/ε))]

/-- A genuinely flat cutoff at radii ≤1 and ≥2 has its Cartesian
scaled correction supported on the model annulus, including at endpoints. -/
theorem nativePlaneRadialCorrection_scaled_off {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hflat : ∀ r ∉ Ioo (1:ℝ) 2, deriv φ r = 0)
    (z : ℂ) (hz : z ∉ nativeComplexAnnulus ε) :
    nativePlaneCartesianCoefficient (nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))) z = 0 := by
  let ψ : ℝ → ℝ := fun r => φ (r/ε)
  let A := nativePlaneRadialCorrection w θ μ ψ
  by_cases h0 : z = 0
  · have hs : z ∈ (nativeWeightAction w).fixedLocus :=
      (nativeWeight_fixed_iff_zero w hw z).mpr h0
    have ho : z ∉ (nativeWeightAction w).movingLocus := fun h => h hs
    change (show NativeAlt ℂ 2 from nativeOpenFormExtend _ A z) nativeComplexFrame = 0
    rw [nativeOpenFormExtend_off _ _ ho]
    rfl
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    let p : nativePositivePolarParams := ⟨(‖z‖,Complex.arg z),hpos⟩
    have hz' : nativeWeightBoundary ‖z‖ (Complex.arg z) = z := by
      unfold nativeWeightBoundary
      rw [Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hPolar : Complex.polarCoord.symm p.val = z :=
      (nativeWeightBoundary_eq_complexPolar _ _).symm.trans hz'
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.div_const _)
    have H₁ := nativeWeightPolar_eval₂_cartesian hw A p
    have H₂ := nativeWeightPolar_cutoffCorrection w hw ψ hψ θ μ p
    have H := H₁.symm.trans H₂
    change ‖z‖ * nativePlaneCartesianCoefficient A (Complex.polarCoord.symm p.val) =
      deriv ψ ‖z‖ * (-(μ (nativeWeightBoundary ‖z‖ (Complex.arg z)))/(w:ℝ)) at H
    have hR : ‖z‖ / ε ∉ Ioo (1:ℝ) 2 := by
      intro h
      apply hz
      change ε < ‖z‖ ∧ ‖z‖ < 2*ε
      have a := (lt_div_iff₀ hε).mp h.1
      have b := (div_lt_iff₀ hε).mp h.2
      exact ⟨by simpa only [one_mul] using a,b⟩
    have hDer : deriv ψ ‖z‖ = 0 := by
      rw [show deriv ψ ‖z‖ = deriv φ (‖z‖/ε)*ε⁻¹ from nativeScaledRadialDerivative φ hφ ε ‖z‖,
        hflat _ hR, zero_mul]
    rw [hPolar,hDer,zero_mul] at H
    exact (mul_eq_zero.mp H).resolve_left (ne_of_gt hpos)

end CannasHarness.Smooth.NativeCutoffStokes
