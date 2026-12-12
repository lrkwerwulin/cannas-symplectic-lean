import CannasHarness.Chapter11HoferNativeStandardS3AffineFlux
import CannasHarness.Chapter11HoferNativePositiveLocalEnergy
import CannasHarness.Chapter11HoferNativeEntirePlaneZeroHorizontalConstancy

/-! Exact energy π for a genuine explicit nonconstant entire plane
in the symplectization of the literal earlier standard S³ contact
form. One angular turn has only one counted seam. The upper bound
holds for every admissible cutoff and the constant-one cutoff
attains it. This is not arbitrary-contact sphere existence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Metric Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeStandardS3
open Ch11ActualStandardS3Radial Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IP" => 𝓘(ℝ,P)
local notation "α₀" => actualWeinsteinStandardAlphaS3
local notation "R₀" => nativeHoferStandardS3Reeb
local notation "J" => nativeHoferStandardS3J
local notation "F" => nativeHoferStandardS3AffineCRPlane
local notation "u" => nativeHoferS3PlaneProjection
local notation "a" => nativeHoferS3PlaneHeight
local notation "χ" => nativeHoferLogPolar
local notation "k" => nativeHoferTurn
local notation "uχ" => nativeHoferS3LogProjection
local notation "aχ" => nativeHoferS3LogHeight
local notation "r" => nativeHoferS3LogRadius
local notation "w" => nativeHoferS3LogRowWeight

private def annularFundamentalStrip : Set P := (univ:Set ℝ)×ˢ Ioc (0:ℝ) 1
private def annularWindow (n : ℕ) : Set P := Ioc (-(n:ℝ)) (n:ℝ)×ˢ Ioc (0:ℝ) 1

private theorem annular_window_mono : Monotone annularWindow := by
  intro n m h
  have h' : (n:ℝ)≤m := Nat.cast_le.mpr h
  exact Set.prod_mono (Ioc_subset_Ioc (neg_le_neg h') h') subset_rfl

private theorem annular_window_subset (n : ℕ) : annularWindow n⊆annularFundamentalStrip :=
  Set.prod_mono (subset_univ _) subset_rfl

private theorem annular_window_exhaust : (⋃ n, annularWindow n)=annularFundamentalStrip := by
  apply Subset.antisymm
  · exact iUnion_subset annular_window_subset
  · intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt |z.1|
    change z.1∈(univ:Set ℝ) ∧ z.2∈Ioc (0:ℝ) 1 at hz
    refine mem_iUnion.mpr ⟨n,⟨⟨?_,?_⟩,hz.2⟩⟩
    · exact (neg_lt_neg hn).trans_le (neg_abs_le _)
    · exact (le_abs_self _).trans hn.le

private def logDensity (c : AdmissibleHoferCutoff) : P→ℝ :=
  actualHoferDensity α₀ uχ aχ c.toFun

private theorem log_density_continuous (c : AdmissibleHoferCutoff) : Continuous (logDensity c) :=
  continuous_iff_continuousAt.mpr (fun z=>actual_hofer_density_continuousAt α₀
    native_hofer_S3_standard_alpha_smooth uχ isOpen_univ native_hofer_S3_log_projection_smooth.contMDiffOn
    aχ c.toFun z (mem_univ z) native_hofer_S3_log_height_smooth.contDiffAt c.smooth.contDiffAt)

private theorem log_density_nonnegative (c : AdmissibleHoferCutoff) (z : P) : 0≤logDensity c z :=
  actual_hofer_density_nonnegative α₀ native_hofer_S3_standard_alpha_smooth R₀
    native_hofer_S3_standard_is_normalized_Reeb (J (uχ z)) uχ isOpen_univ
    native_hofer_S3_log_projection_smooth.contMDiffOn aχ c.toFun z (mem_univ z)
    (native_hofer_S3_log_height_smooth.differentiable (by simp) z)
    (c.smooth.differentiable (by simp) (aχ z)) (native_hofer_S3_log_CR z) (c.lower _) (c.deriv_nonneg _)
    (native_horizontal_strict_J_nonnegative α₀ J native_hofer_S3_J_strict_positive (uχ z))

private theorem log_density_window_flux (c : AdmissibleHoferCutoff) (n : ℕ) :
    (∫⁻ z in annularWindow n,ENNReal.ofReal (logDensity c z) ∂volume)=
      ENNReal.ofReal (nativeCutoffEndFlux α₀ uχ aχ c.toFun (n:ℝ) -
        nativeCutoffEndFlux α₀ uχ aχ c.toFun (-(n:ℝ))) := by
  have hi : IntegrableOn (logDensity c) (annularWindow n) volume := by
    have hc : IntegrableOn (logDensity c) (Icc (-(n:ℝ)) (n:ℝ)×ˢ Icc (0:ℝ) 1) volume :=
      (log_density_continuous c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (log_density_nonnegative c))]
  have hle : -(n:ℝ)≤(n:ℝ) := (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  have hU (s : ℝ) : uχ (s,1)=uχ (s,0) := by
    simpa [nativeHoferS3LogProjection] using native_hofer_log_polar_seam u s 0
  have hA (s : ℝ) : aχ (s,1)=aχ (s,0) := by
    simpa [nativeHoferS3LogHeight] using native_hofer_log_polar_seam a s 0
  exact congrArg ENNReal.ofReal
    (actual_hofer_cutoff_strip_boundary_flux α₀ native_hofer_S3_standard_alpha_smooth uχ
      native_hofer_S3_log_projection_smooth aχ native_hofer_S3_log_height_smooth c.toFun
      c.smooth hU hA (-(n:ℝ)) (n:ℝ) hle)

private theorem actual_cartesian_cutoff_eq_annular (c : AdmissibleHoferCutoff) :
    (∫⁻ z in (univ:Set P),ENNReal.ofReal (actualHoferDensity α₀ u a c.toFun z) ∂volume)=
      ∫⁻ z in annularFundamentalStrip,ENNReal.ofReal (logDensity c z) ∂volume := by
  have hAE : nativeHoferLogSlitStrip=ᵐ[(volume : Measure P)] annularFundamentalStrip :=
    Measure.set_prod_ae_eq (EventuallyEq.rfl) Ioo_ae_eq_Ioc
  rw [←setLIntegral_congr hAE,setLIntegral_univ]
  rw [←native_hofer_log_polar_lintegral_full_turn (fun q=>ENNReal.ofReal (actualHoferDensity α₀ u a c.toFun q))]
  apply setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
  intro z _
  change ENNReal.ofReal (nativeHoferLogJacobian z)*ENNReal.ofReal
      (actualHoferDensity α₀ u a c.toFun (χ z))=ENNReal.ofReal (logDensity c z)
  rw [←ENNReal.ofReal_mul (native_hofer_log_Jacobian_pos z).le]
  congr 1
  exact (actual_hofer_native_log_polar_cutoff_density α₀ native_hofer_S3_standard_alpha_smooth R₀
    (fun p v=>J p v) F c.toFun c.smooth z).symm

theorem native_hofer_S3_affine_energy_le_pi :
    actualOpenDomainHoferEnergy α₀ u a (univ:Set P)≤ENNReal.ofReal Real.pi := by
  apply iSup_le
  intro c
  rw [actual_cartesian_cutoff_eq_annular,←annular_window_exhaust,
    setLIntegral_iUnion_of_directed _ annular_window_mono.directed_le]
  apply iSup_le
  intro n
  rw [log_density_window_flux]
  exact ENNReal.ofReal_le_ofReal ((sub_le_self _
    (native_hofer_S3_log_cutoff_flux_bounds c (-(n:ℝ))).1).trans
    (native_hofer_S3_log_cutoff_flux_bounds c (n:ℝ)).2)

theorem native_hofer_S3_log_row_weight_atBot :
    Tendsto w atBot (𝓝 0) := by
  have hz : Tendsto r atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot native_hofer_turn_pos)
  have hq := (hz.pow 2).div ((hz.pow 2).add tendsto_const_nhds) (by norm_num : (0:ℝ)^2+1≠0)
  change Tendsto (fun s : ℝ=>Real.pi*(r s^2/(r s^2+1))) atBot (𝓝 0)
  simpa using hq.const_mul Real.pi

theorem native_hofer_S3_log_row_weight_atTop :
    Tendsto w atTop (𝓝 Real.pi) := by
  have hz : Tendsto r atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop native_hofer_turn_pos)
  have hsq : Tendsto (fun s : ℝ=>r s^2) atTop atTop := by
    simpa only [pow_two] using hz.atTop_mul_atTop₀ hz
  have hInv : Tendsto (fun s : ℝ=>(r s^2+1)⁻¹) atTop (𝓝 0) :=
    (hsq.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have h1 : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (h1.sub hInv).const_mul Real.pi
  have hEq (s : ℝ) : Real.pi*(1-(r s^2+1)⁻¹)=w s := by
    unfold nativeHoferS3LogRowWeight
    apply congrArg (Real.pi*·)
    have hp : 0<r s^2+1 := by positivity
    field_simp
    ring
  simpa only [sub_zero,mul_one] using h.congr hEq

/-- Exact all-cutoff Cartesian energy, with π determined at the
original half-Liouville scale, not chosen by normalization. -/
theorem native_hofer_S3_affine_energy_eq_pi :
    actualOpenDomainHoferEnergy α₀ u a (univ:Set P)=ENNReal.ofReal Real.pi := by
  apply le_antisymm native_hofer_S3_affine_energy_le_pi
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hHi : Tendsto (fun n : ℕ=>w (n:ℝ)) atTop (𝓝 Real.pi) :=
    native_hofer_S3_log_row_weight_atTop.comp hNat
  have hLo : Tendsto (fun n : ℕ=>w (-(n:ℝ))) atTop (𝓝 0) :=
    native_hofer_S3_log_row_weight_atBot.comp (tendsto_neg_atTop_atBot.comp hNat)
  have hW : Tendsto (fun n : ℕ=>w (n:ℝ)-w (-(n:ℝ))) atTop (𝓝 Real.pi) := by
    simpa only [sub_zero] using hHi.sub hLo
  apply le_of_tendsto (ENNReal.tendsto_ofReal hW)
  exact Eventually.of_forall fun n=>by
    have hWin := log_density_window_flux unitHoferCutoff n
    rw [native_hofer_S3_log_weighted_flux,native_hofer_S3_log_weighted_flux] at hWin
    simp only [unitHoferCutoff,one_mul] at hWin
    rw [←hWin]
    refine (lintegral_mono_set (annular_window_subset n)).trans ?_
    rw [←actual_cartesian_cutoff_eq_annular]
    exact le_iSup (fun c : AdmissibleHoferCutoff=>
      ∫⁻ z in (univ:Set P),ENNReal.ofReal (actualHoferDensity α₀ u a c.toFun z) ∂volume) unitHoferCutoff

theorem native_hofer_S3_affine_energy_finite :
    actualOpenDomainHoferEnergy α₀ u a (univ:Set P)<(∞:ℝ≥0∞) := by
  rw [native_hofer_S3_affine_energy_eq_pi]
  exact ENNReal.ofReal_lt_top

/-- No existence/energy premise: the named map itself is a smooth
nonconstant finite-energy whole plane for precisely the native
standard sphere structures used above. -/
theorem actual_native_standard_S3_nonconstant_finite_energy_plane :
    ∃ G : NativeWholePlaneCRMap α₀ R₀ (fun p v=>J p v),
      G.u=u ∧ G.a=a ∧
      (∃ x y : P,(G.a x,G.u x)≠(G.a y,G.u y)) ∧
      actualOpenDomainHoferEnergy α₀ G.u G.a (univ:Set P)=ENNReal.ofReal Real.pi ∧
      actualOpenDomainHoferEnergy α₀ G.u G.a (univ:Set P)<(∞:ℝ≥0∞) :=
  ⟨F,rfl,rfl,native_hofer_S3_affine_plane_nonconstant,
    native_hofer_S3_affine_energy_eq_pi,native_hofer_S3_affine_energy_finite⟩

#print axioms native_hofer_S3_affine_energy_le_pi
#print axioms native_hofer_S3_log_row_weight_atTop
#print axioms native_hofer_S3_affine_energy_eq_pi
#print axioms actual_native_standard_S3_nonconstant_finite_energy_plane
end CannasHarness.Smooth.Ch11HoferNativeStandardS3
