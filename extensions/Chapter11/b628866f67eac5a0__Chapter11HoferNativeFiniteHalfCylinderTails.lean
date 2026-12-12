import CannasHarness.Chapter11HoferHalfStripMeasure
import CannasHarness.Chapter11HoferNativeSupremumEnergy

/-! Given a smooth compatible cylindrical CR lift on the open
half-plane, finite actual Hofer energy controls genuinely measured
horizontal and fixed-cutoff tails and a common sequence of late
slices. The result is not uniform in the cutoff, does not assert
pointwise/end convergence, and produces no curve or orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def hoferOpenHalfPlane : Set P := Ioi (0:ℝ) ×ˢ (univ:Set ℝ)

theorem hoferOpenHalfPlane_isOpen : IsOpen hoferOpenHalfPlane :=
  isOpen_Ioi.prod isOpen_univ

theorem halfStripTail_subset_hoferOpenHalfPlane {r : ℝ} (hr : 0≤r) :
    halfStripTail r⊆hoferOpenHalfPlane :=
  Set.prod_mono (Ioi_subset_Ioi hr) (subset_univ _)

/-- A given actual half-plane lift with the genuine native
cylindrical CR component equations on the open half-plane. -/
structure NativeHalfStripCRMap (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E) where
  u : P→M
  a : P→ℝ
  smooth_u : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane
  smooth_a : ContDiffOn ℝ ∞ a hoferOpenHalfPlane
  equations : ∀ z∈hoferOpenHalfPlane, CylindricalCRAt α R (J (u z)) u a z

/-- Horizontal dα-area in the genuine Reeb splitting at the
actual native derivative of the given map. -/
def nativeHalfHorizontalDensity (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→E) (u : P→M) (z : P) : ℝ :=
  let p := u z
  let v := reebProjection α R p (mfderiv IP IE u z domainS)
  Form.eval₂ (Form.exteriorDerivative α) p v (J p v)

def unitHoferCutoff : AdmissibleHoferCutoff where
  toFun := fun _=>1
  smooth := contDiff_const
  lower := fun _=>zero_le_one
  upper := fun _=>le_rfl
  deriv_nonneg := fun _=>by simp

/-- The constant-one admissible cutoff is exactly the true
horizontal dα density, not an abstract domination premise. -/
theorem actual_halfStrip_horizontal_eq_unit_cutoff
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (z : P) (hz : z∈hoferOpenHalfPlane) :
    nativeHalfHorizontalDensity α R J F.u z =
      actualHoferDensity α F.u F.a unitHoferCutoff.toFun z := by
  have ha : DifferentiableAt ℝ F.a z :=
    ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := actual_hofer_density_identity α hα R hR (J (F.u z)) F.u hoferOpenHalfPlane_isOpen
    F.smooth_u F.a (fun _=>1) z hz ha (differentiableAt_const (c:=(1:ℝ))) (F.equations z hz)
  simpa [nativeHalfHorizontalDensity,unitHoferCutoff] using h.symm

private theorem actual_halfStrip_cutoff_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→E) (F : NativeHalfStripCRMap α R J) (c : AdmissibleHoferCutoff) :
    ContinuousOn (actualHoferDensity α F.u F.a c.toFun) hoferOpenHalfPlane := by
  intro z hz
  exact (actual_hofer_density_continuousAt α hα F.u hoferOpenHalfPlane_isOpen F.smooth_u
    F.a c.toFun z hz ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz))
    c.smooth.contDiffAt).continuousWithinAt

/-- Pointwise signs come from actual cylindrical CR and tameness,
not from a supplied sign of the integrands. -/
theorem actual_halfStrip_horizontal_and_cutoff_nonnegative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (c : AdmissibleHoferCutoff) (z : P) (hz : z∈hoferOpenHalfPlane) :
    0≤nativeHalfHorizontalDensity α R J F.u z ∧
      0≤actualHoferDensity α F.u F.a c.toFun z := by
  constructor
  · unfold nativeHalfHorizontalDensity
    exact hJ _ _ (reebProjection_in_contact_plane α R hR _ _)
  · exact actual_hofer_density_nonnegative α hα R hR (J (F.u z)) F.u hoferOpenHalfPlane_isOpen
      F.smooth_u F.a c.toFun z hz
      (((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt
        (by simp)) (c.smooth.differentiable (by simp) (F.a z))
      (F.equations z hz) (c.lower _) (c.deriv_nonneg _) (hJ (F.u z))

/-- A genuine one-dimensional t-slice, not a chosen a.e. version. -/
def nativeHalfSliceIntegral (g : P→ℝ) (s : ℝ) : ℝ≥0∞ :=
  halfStripSlice (fun z=>ENNReal.ofReal (g z)) s

/-- A genuine smooth-density slice at each positive s is finite on
the compact t-window, not just an almost-everywhere assertion. -/
theorem nativeHalfSlice_finite_of_continuity (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane)
    (s : ℝ) (hs : 0<s) : nativeHalfSliceIntegral g s < (∞ : ℝ≥0∞) := by
  have hc : Continuous (fun t : ℝ=>g (s,t)) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  have hi : IntegrableOn (fun t : ℝ=>g (s,t)) (Ioc (0:ℝ) 1) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))).mono_set
      Ioc_subset_Icc_self
  have hin : Integrable (fun t : ℝ=>‖g (s,t)‖) (volume.restrict (Ioc (0:ℝ) 1)) := hi.norm
  change (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (g (s,t))) < (∞ : ℝ≥0∞)
  refine (lintegral_mono (fun t=>ENNReal.ofReal_le_ofReal (Real.le_norm_self _))).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hin (Eventually.of_forall (fun _=>norm_nonneg _))]
  exact ENNReal.ofReal_lt_top

private def halfZeroOutside (g : P→ℝ) : P→ℝ≥0∞ := by
  classical
  exact hoferOpenHalfPlane.piecewise (fun z=>ENNReal.ofReal (g z)) (fun _=>0)

private theorem halfZeroOutside_eq (g : P→ℝ) {z : P} (hz : z∈hoferOpenHalfPlane) :
    halfZeroOutside g z=ENNReal.ofReal (g z) := by
  classical
  simp [halfZeroOutside,hz]

private theorem halfZeroOutside_measurable (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane) :
    Measurable (halfZeroOutside g) := by
  classical
  exact (ENNReal.continuous_ofReal.comp_continuousOn hg).measurable_piecewise
    continuous_const.continuousOn hoferOpenHalfPlane_isOpen.measurableSet

private theorem halfZeroOutside_eq_lintegral_tail (g : P→ℝ) {r : ℝ} (hr : 0≤r) :
    (∫⁻ z in halfStripTail r, halfZeroOutside g z ∂(volume.prod volume)) =
      ∫⁻ z in halfStripTail r, ENNReal.ofReal (g z) ∂(volume.prod volume) :=
  setLIntegral_congr_fun (halfStripTail_measurable r)
    (fun _ hz=>halfZeroOutside_eq g (halfStripTail_subset_hoferOpenHalfPlane hr hz))

private theorem halfZeroOutside_eq_slice (g : P→ℝ) {s : ℝ} (hs : 0<s) :
    halfStripSlice (halfZeroOutside g) s=nativeHalfSliceIntegral g s := by
  unfold halfStripSlice nativeHalfSliceIntegral
  exact lintegral_congr (fun t=>halfZeroOutside_eq g (show (s,t)∈hoferOpenHalfPlane from
    ⟨hs,mem_univ t⟩))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_halfStrip_cutoff_finite_of_energy
    (α : Form E M 1) (u : P→M) (a : P→ℝ)
    (hE : actualOpenDomainHoferEnergy α u a halfStripBand<(∞ : ℝ≥0∞)) (c : AdmissibleHoferCutoff) :
    (∫⁻ z in halfStripBand, ENNReal.ofReal (actualHoferDensity α u a c.toFun z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) := by
  have hLe :
      (∫⁻ z in halfStripBand, ENNReal.ofReal (actualHoferDensity α u a c.toFun z) ∂(volume.prod volume)) ≤
        actualOpenDomainHoferEnergy α u a halfStripBand := by
    exact le_iSup (fun d : AdmissibleHoferCutoff=>
      ∫⁻ z in halfStripBand, ENNReal.ofReal (actualHoferDensity α u a d.toFun z) ∂(volume.prod volume)) c
  exact hLe.trans_lt hE

/-- Given finite actual Hofer energy, the exact horizontal area and
the exact energy for any single fixed cutoff both have vanishing
large tails and a common sequence of vanishing true t-slices. -/
theorem actual_finite_hofer_halfStrip_tails_and_common_slices
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (c : AdmissibleHoferCutoff)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞)) :
    (∫⁻ z in halfStripBand, ENNReal.ofReal (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) ∧
    (∫⁻ z in halfStripBand, ENNReal.ofReal (actualHoferDensity α F.u F.a c.toFun z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) ∧
    Tendsto (fun r : ℝ=>∫⁻ z in halfStripTail r, ENNReal.ofReal
      (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ=>∫⁻ z in halfStripTail r, ENNReal.ofReal
      (actualHoferDensity α F.u F.a c.toFun z) ∂(volume.prod volume)) atTop (𝓝 0) ∧
    ∃ s : ℕ→ℝ, Tendsto s atTop atTop ∧ (∀ n : ℕ, (n:ℝ)<s n) ∧
      Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u) (s n))
        atTop (𝓝 0) ∧
      Tendsto (fun n=>nativeHalfSliceIntegral (actualHoferDensity α F.u F.a c.toFun) (s n))
        atTop (𝓝 0) := by
  let H := nativeHalfHorizontalDensity α R J F.u
  let W := actualHoferDensity α F.u F.a c.toFun
  have hCutFinite := actual_halfStrip_cutoff_finite_of_energy α F.u F.a hE c
  have hUnitFinite := actual_halfStrip_cutoff_finite_of_energy α F.u F.a hE unitHoferCutoff
  have hHUnit (z : P) (hz : z∈hoferOpenHalfPlane) :
      H z=actualHoferDensity α F.u F.a unitHoferCutoff.toFun z :=
    actual_halfStrip_horizontal_eq_unit_cutoff α hα R hR J F z hz
  have hHFin : (∫⁻ z in halfStripBand, ENNReal.ofReal (H z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) := by
    have heq : (∫⁻ z in halfStripBand, ENNReal.ofReal (H z) ∂(volume.prod volume)) =
        ∫⁻ z in halfStripBand, ENNReal.ofReal (actualHoferDensity α F.u F.a unitHoferCutoff.toFun z)
          ∂(volume.prod volume) :=
      setLIntegral_congr_fun (halfStripTail_measurable 0) (fun z hz=>
        congrArg ENNReal.ofReal (hHUnit z (halfStripTail_subset_hoferOpenHalfPlane le_rfl hz)))
    rw [heq]
    exact hUnitFinite
  have hHcont : ContinuousOn H hoferOpenHalfPlane :=
    (actual_halfStrip_cutoff_continuousOn α hα R J F unitHoferCutoff).congr hHUnit
  have hWcont : ContinuousOn W hoferOpenHalfPlane := actual_halfStrip_cutoff_continuousOn α hα R J F c
  have hHe : (∫⁻ z in halfStripBand, halfZeroOutside H z ∂(volume.prod volume))<(∞ : ℝ≥0∞) := by
    change (∫⁻ z in halfStripTail (0:ℝ), halfZeroOutside H z ∂(volume.prod volume))<(∞ : ℝ≥0∞)
    rw [halfZeroOutside_eq_lintegral_tail H (r:=0) le_rfl]
    exact hHFin
  have hWe : (∫⁻ z in halfStripBand, halfZeroOutside W z ∂(volume.prod volume))<(∞ : ℝ≥0∞) := by
    change (∫⁻ z in halfStripTail (0:ℝ), halfZeroOutside W z ∂(volume.prod volume))<(∞ : ℝ≥0∞)
    rw [halfZeroOutside_eq_lintegral_tail W (r:=0) le_rfl]
    exact hCutFinite
  refine ⟨hHFin,hCutFinite,?_,?_,?_⟩
  · apply (finite_halfStrip_tails_tendsto_zero (halfZeroOutside H) hHe).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact halfZeroOutside_eq_lintegral_tail H hr
  · apply (finite_halfStrip_tails_tendsto_zero (halfZeroOutside W) hWe).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact halfZeroOutside_eq_lintegral_tail W hr
  · obtain ⟨s,hs,hsn,hS1,hS2⟩ := finite_halfStrip_two_densities_common_vanishing_slices
      (halfZeroOutside H) (halfZeroOutside W) (halfZeroOutside_measurable H hHcont)
      (halfZeroOutside_measurable W hWcont) hHe hWe
    refine ⟨s,hs,hsn,hS1.congr' ?_,hS2.congr' ?_⟩
    · exact Eventually.of_forall (fun n=>
        halfZeroOutside_eq_slice H ((Nat.cast_nonneg n).trans_lt (hsn n)))
    · exact Eventually.of_forall (fun n=>
        halfZeroOutside_eq_slice W ((Nat.cast_nonneg n).trans_lt (hsn n)))

#print axioms nativeHalfSlice_finite_of_continuity
#print axioms actual_halfStrip_horizontal_eq_unit_cutoff
#print axioms actual_halfStrip_horizontal_and_cutoff_nonnegative
#print axioms actual_finite_hofer_halfStrip_tails_and_common_slices
end CannasHarness.Smooth.Ch11HoferEnergy
