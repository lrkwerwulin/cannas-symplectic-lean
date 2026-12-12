import CannasHarness.Chapter11HoferNativeBishopCayleyPrechartHeightGapRegularity

/-! The native real Cayley chart uses c=ρ/(2r). On its true real
seam s=0, the increasing s axis maps to the literal outward
Euclidean unit radial vector times ρ/(1+(ct)^2), not to the inward
normal and not to unit speed in the Cartesian product norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22500000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Complex Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeHoferRoundOutwardUnit (r : ℝ) (x : P) : P := r⁻¹ • x

def nativeHoferCayleySeamNormalFactor (r ρ t : ℝ) : ℝ :=
  ρ/(1+(nativeCayleyScale r ρ*t)^2)

theorem native_hofer_Cayley_seam_normal_factor_pos_le (r ρ t : ℝ) (hρ : 0<ρ) :
    0<nativeHoferCayleySeamNormalFactor r ρ t ∧ nativeHoferCayleySeamNormalFactor r ρ t≤ρ := by
  let d := 1+(nativeCayleyScale r ρ*t)^2
  have hd : 0<d := by dsimp [d]; positivity
  have hOne : 1≤d := by dsimp [d]; linarith only [sq_nonneg (nativeCayleyScale r ρ*t)]
  exact ⟨div_pos hρ hd,(div_le_iff₀ hd).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hρ.le)⟩

theorem native_hofer_round_outward_is_Euclidean_unit (r : ℝ) (hr : 0<r) (x : P)
    (hx : x∈nativeRoundBoundary r) :
    ‖Complex.equivRealProdCLM.symm (nativeHoferRoundOutwardUnit r x)‖=1 ∧
    nativeRoundNormalEval x (nativeHoferRoundOutwardUnit r x)=r := by
  have hX := native_round_circle_complex_norm hr hx
  constructor
  · unfold nativeHoferRoundOutwardUnit
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hX,inv_mul_cancel₀ hr.ne']
  · have hxR : nativeHoferRadiusSq x=r^2 := hx
    have hD : nativeRoundNormalEval x (nativeHoferRoundOutwardUnit r x)=r⁻¹*nativeHoferRadiusSq x := by
      change x.1*(r⁻¹*x.1)+x.2*(r⁻¹*x.2)=r⁻¹*(x.1^2+x.2^2)
      ring
    rw [hD,hxR]
    field_simp [hr.ne']

theorem native_hofer_Cayley_seam_world_deriv_is_positive_outward
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q w : ℂ) (hw : w.re=0) :
    nativeCayleyWorldDeriv r ρ q w=
      (nativeHoferCayleySeamNormalFactor r ρ w.im:ℂ)*((r:ℂ)⁻¹*nativeCayleyWorld r ρ q w) := by
  let c := nativeCayleyScale r ρ
  let d := nativeCayleyDenom c w
  let D := 1+(c*w.im)^2
  have hd : d≠0 := native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le hw.le
  have hD : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<D by dsimp [D]; positivity).ne'
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hProd : d*(1+(c:ℂ)*w)=(D:ℂ) := by
    apply Complex.ext <;>
      simp [d,D,nativeCayleyDenom,Complex.mul_re,Complex.mul_im,hw,pow_two]
  let v := (1+(c:ℂ)*w)/d
  have hFrac : v/(D:ℂ)=1/d^2 := by
    apply (div_eq_iff hD).mpr
    rw [←hProd]
    dsimp [v]
    field_simp [hd]
  calc
    nativeCayleyWorldDeriv r ρ q w=(ρ:ℂ)*q*(1/d^2) := by
      unfold nativeCayleyWorldDeriv nativeCayleyRescaledDeriv
      change (ρ:ℂ)*(q/d^2)=(ρ:ℂ)*q*(1/d^2)
      ring
    _=(ρ:ℂ)*q*(v/(D:ℂ)) := by rw [hFrac]
    _=(nativeHoferCayleySeamNormalFactor r ρ w.im:ℂ)*((r:ℂ)⁻¹*nativeCayleyWorld r ρ q w) := by
      unfold nativeHoferCayleySeamNormalFactor nativeCayleyWorld nativeUnitCayley
      rw [Complex.ofReal_div]
      change (ρ:ℂ)*q*(v/(D:ℂ))=((ρ:ℂ)/(D:ℂ))*((r:ℂ)⁻¹*(q*(r:ℂ)*v))
      field_simp [hD,hrC]

theorem actual_native_Cayley_seam_first_axis_is_positive_outward_unit
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1) (z : P) (hz : z.1=0) :
    let T := nativeCayleyDiskChart r ρ q
    let ν := nativeHoferRoundOutwardUnit r (T z)
    let fac := nativeHoferCayleySeamNormalFactor r ρ z.2
    T z∈nativeRoundBoundary r ∧ ‖Complex.equivRealProdCLM.symm ν‖=1 ∧ nativeRoundNormalEval (T z) ν=r ∧
      0<fac ∧ fac≤ρ ∧ fderiv ℝ T z domainS=fac • ν := by
  let T := nativeCayleyDiskChart r ρ q
  have hR : T z∈nativeRoundBoundary r :=
    (((native_cayley_cartesian_bijective_boundary hr hρ q hq).mapsTo hz)).1
  obtain ⟨hNorm,hDot⟩ := native_hofer_round_outward_is_Euclidean_unit r hr (T z) hR
  obtain ⟨hPos,hCap⟩ := native_hofer_Cayley_seam_normal_factor_pos_le r ρ z.2 hρ
  refine ⟨hR,hNorm,hDot,hPos,hCap,?_⟩
  have hT := (native_cayley_left_hasFDerivAt hr hρ q z hz.le).fderiv
  have hw : (Complex.equivRealProdCLM.symm z).re=0 := hz
  have hI := congrArg CE (native_hofer_Cayley_seam_world_deriv_is_positive_outward hr hρ q (Complex.equivRealProdCLM.symm z) hw)
  change fderiv ℝ T z domainS=nativeHoferCayleySeamNormalFactor r ρ z.2 •
    (r⁻¹ • CE (nativeCayleyWorld r ρ q (Complex.equivRealProdCLM.symm z)))
  rw [hT,(native_cayley_prod_multiplier_columns _).1,←map_smul,←map_smul]
  simpa only [Complex.real_smul,Complex.ofReal_inv,show (Complex.equivRealProdCLM.symm z).im=z.2 from rfl] using hI

#print axioms native_hofer_Cayley_seam_normal_factor_pos_le
#print axioms native_hofer_round_outward_is_Euclidean_unit
#print axioms native_hofer_Cayley_seam_world_deriv_is_positive_outward
#print axioms actual_native_Cayley_seam_first_axis_is_positive_outward_unit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
