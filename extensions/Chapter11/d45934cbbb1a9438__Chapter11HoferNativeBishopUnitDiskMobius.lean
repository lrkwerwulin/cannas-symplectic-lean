import CannasHarness.Chapter11HoferNativeCayleyConformalDerivatives

/-! A true source unit-disk reparametrization with its inverse,
literal compact-disk and circle images, and actual real derivative
obtained from the complex derivative on an open pole-free set. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Complex
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "denom" => nativeCayleyDenom

def nativeBishopUnitMobius (p : ℝ) (w : ℂ) : ℂ := (w-(p:ℂ))/denom p w

def nativeBishopScaledDiskMobius (p a : ℝ) (z : P) : P :=
  CE ((a:ℂ)*nativeBishopUnitMobius p (Complex.equivRealProdCLM.symm z))

def nativeBishopDiskMobiusDomain (p : ℝ) : Set P :=
  Complex.equivRealProdCLM.symm ⁻¹' {w : ℂ|denom p w≠0}

theorem native_bishop_mobius_disk_domain_open (p : ℝ) :
    IsOpen (nativeBishopDiskMobiusDomain p) :=
  (isOpen_ne_fun ((continuous_const : Continuous (fun _ : ℂ=>(1:ℂ))).sub
    (continuous_const.mul continuous_id)) continuous_const).preimage Complex.equivRealProdCLM.symm.continuous

theorem native_bishop_mobius_denom_nonzero_closed_disk {p : ℝ} (hp : |p|<1)
    {w : ℂ} (hw : ‖w‖≤1) : denom p w≠0 := by
  have h : ‖(p:ℂ)*w‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hw (abs_nonneg p)).trans_eq (mul_one |p|)).trans_lt hp
  intro hD
  change (1:ℂ)-(p:ℂ)*w=0 at hD
  rw [← sub_eq_zero.mp hD,norm_one] at h
  exact (lt_irrefl (1:ℝ)) h

theorem native_bishop_mobius_disk_domain_contains_closed {p : ℝ} (hp : |p|<1) :
    nativeHoferRoundClosedDisk 1⊆nativeBishopDiskMobiusDomain p := by
  intro z hz
  have hz' : ‖Complex.equivRealProdCLM.symm z‖^2≤(1:ℝ)^2 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    rwa [native_round_radius_sq_of_prod] at hz
  exact native_bishop_mobius_denom_nonzero_closed_disk hp
    ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hz')

theorem native_bishop_mobius_true_norm_difference (p : ℝ) (w : ℂ) :
    ‖denom p w‖^2-‖w-(p:ℂ)‖^2=(1-p^2)*(1-‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,nativeCayleyDenom,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,zero_sub]
  ring

theorem native_bishop_mobius_closed_and_open_norm {p : ℝ} (hp : |p|<1) (w : ℂ) (hw : ‖w‖≤1) :
    ‖nativeBishopUnitMobius p w‖≤1 ∧
      (‖w‖<1→‖nativeBishopUnitMobius p w‖<1) ∧
      (‖w‖=1→‖nativeBishopUnitMobius p w‖=1) := by
  have hp₂ : p^2<1 := by
    have hh := (sq_lt_sq₀ (abs_nonneg p) zero_le_one).mpr hp
    rwa [sq_abs,one_pow] at hh
  have hD : 0<‖denom p w‖ := norm_pos_iff.mpr (native_bishop_mobius_denom_nonzero_closed_disk hp hw)
  have hSq := native_bishop_mobius_true_norm_difference p w
  have hSqW : ‖w‖^2≤1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  simp only [nativeBishopUnitMobius,norm_div]
  refine ⟨(div_le_one hD).mpr ((sq_le_sq₀ (norm_nonneg _) hD.le).mp ?_),?_,?_⟩
  · linarith only [hSq,mul_nonneg (sub_nonneg.mpr hp₂.le) (sub_nonneg.mpr hSqW)]
  · intro hw'
    have hWs : ‖w‖^2<(1:ℝ)^2 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hw'
    apply (div_lt_one hD).mpr
    apply (sq_lt_sq₀ (norm_nonneg _) hD.le).mp
    have hh := mul_pos (sub_pos.mpr hp₂) (sub_pos.mpr (by simpa only [one_pow] using hWs))
    linarith only [hSq,hh]
  · intro he
    have hs : ‖denom p w‖^2=‖w-(p:ℂ)‖^2 := by
      rw [he,one_pow,sub_self,mul_zero,sub_eq_zero] at hSq
      exact hSq
    have he' := (sq_eq_sq₀ hD.le (norm_nonneg _)).mp hs
    rw [he',div_self (he' ▸ hD.ne')]

theorem native_bishop_mobius_true_inverse {p : ℝ} (hp : |p|<1) (w : ℂ) (hw : ‖w‖≤1) :
    nativeBishopUnitMobius (-p) (nativeBishopUnitMobius p w)=w := by
  have hd := native_bishop_mobius_denom_nonzero_closed_disk hp hw
  have hd' := native_bishop_mobius_denom_nonzero_closed_disk (p:=-p)
    (by simpa only [abs_neg] using hp) (native_bishop_mobius_closed_and_open_norm hp w hw).1
  change (nativeBishopUnitMobius p w-((-p:ℝ):ℂ)) /
    denom (-p) (nativeBishopUnitMobius p w)=w
  apply (div_eq_iff hd').mpr
  let d := denom p w
  change (w-(p:ℂ))/d-((-p:ℝ):ℂ)=w*(1-((-p:ℝ):ℂ)*((w-(p:ℂ))/d))
  rw [Complex.ofReal_neg,sub_neg_eq_add,neg_mul,sub_neg_eq_add]
  apply mul_right_cancel₀ (show d≠0 from hd)
  calc
    (((w-(p:ℂ))/d+(p:ℂ))*d)=(w-(p:ℂ))+(p:ℂ)*d := by
      rw [add_mul,div_mul_cancel₀ _ hd]
    _=w*(d+(p:ℂ)*(w-(p:ℂ))) := by dsimp [d,nativeCayleyDenom]; ring
    _=(w*(1+(p:ℂ)*((w-(p:ℂ))/d)))*d := by
      rw [mul_assoc w _ d,add_mul,one_mul,mul_assoc (p:ℂ) _ d,div_mul_cancel₀ _ hd]

theorem native_bishop_scaled_mobius_true_closed_and_circle
    {p a : ℝ} (hp : |p|<1) (ha : 0<a) :
    MapsTo (nativeBishopScaledDiskMobius p a) (nativeHoferRoundClosedDisk 1)
      (nativeHoferRoundClosedDisk a) ∧
    MapsTo (nativeBishopScaledDiskMobius p a) (nativeHoferRoundDisk 1) (nativeHoferRoundDisk a) ∧
    MapsTo (nativeBishopScaledDiskMobius p a) (nativeRoundBoundary 1) (nativeRoundBoundary a) ∧
    InjOn (nativeBishopScaledDiskMobius p a) (nativeHoferRoundClosedDisk 1) := by
  let f := nativeBishopScaledDiskMobius p a
  have hMod (z : P) : ‖Complex.equivRealProdCLM.symm (f z)‖=a*‖nativeBishopUnitMobius p (Complex.equivRealProdCLM.symm z)‖ := by
    change ‖Complex.equivRealProdCLM.symm (CE ((a:ℂ)*nativeBishopUnitMobius p (Complex.equivRealProdCLM.symm z)))‖=_
    rw [Complex.equivRealProdCLM.symm_apply_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hSource (z : P) (hz : z∈nativeHoferRoundClosedDisk 1) : ‖Complex.equivRealProdCLM.symm z‖≤1 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    rw [native_round_radius_sq_of_prod] at hz
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hz
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    change nativeHoferRadiusSq (f z)≤a^2
    rw [native_round_radius_sq_of_prod,hMod]
    apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) ha.le).mpr
    exact ((mul_le_mul_of_nonneg_left (native_bishop_mobius_closed_and_open_norm hp _ (hSource z hz)).1
      ha.le).trans_eq (mul_one a))
  · intro z hz
    have hw : ‖Complex.equivRealProdCLM.symm z‖<1 := by
      change nativeHoferRadiusSq z<(1:ℝ)^2 at hz
      rw [native_round_radius_sq_of_prod] at hz
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hz
    change nativeHoferRadiusSq (f z)<a^2
    rw [native_round_radius_sq_of_prod,hMod]
    apply (sq_lt_sq₀ (mul_nonneg ha.le (norm_nonneg _)) ha.le).mpr
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left ((native_bishop_mobius_closed_and_open_norm hp _ hw.le).2.1 hw) ha
  · intro z hz
    have hw : ‖Complex.equivRealProdCLM.symm z‖=1 := by
      change nativeHoferRadiusSq z=(1:ℝ)^2 at hz
      rw [native_round_radius_sq_of_prod] at hz
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hz
    change nativeHoferRadiusSq (f z)=a^2
    rw [native_round_radius_sq_of_prod,hMod,(native_bishop_mobius_closed_and_open_norm hp _ hw.le).2.2 hw,mul_one]
  · intro z hz v hv he
    have h := congrArg Complex.equivRealProdCLM.symm he
    change Complex.equivRealProdCLM.symm (CE ((a:ℂ)*nativeBishopUnitMobius p (Complex.equivRealProdCLM.symm z)))=
      Complex.equivRealProdCLM.symm (CE ((a:ℂ)*nativeBishopUnitMobius p (Complex.equivRealProdCLM.symm v))) at h
    rw [Complex.equivRealProdCLM.symm_apply_apply,Complex.equivRealProdCLM.symm_apply_apply] at h
    have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') h
    have hL := congrArg (nativeBishopUnitMobius (-p)) hh
    rw [native_bishop_mobius_true_inverse hp _ (hSource z hz),
      native_bishop_mobius_true_inverse hp _ (hSource v hv)] at hL
    exact Complex.equivRealProdCLM.symm.injective hL

theorem native_bishop_scaled_mobius_cartesian_smooth (p a : ℝ) :
    ContDiffOn ℝ ∞ (nativeBishopScaledDiskMobius p a) (nativeBishopDiskMobiusDomain p) := by
  have hM : ContDiffOn ℂ ∞ (fun w=> (a:ℂ)*nativeBishopUnitMobius p w) {w : ℂ|denom p w≠0} := by
    apply contDiffOn_const.mul
    exact (contDiff_id.sub contDiff_const).contDiffOn.div
      (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn (fun _ hw=>hw)
  exact Complex.equivRealProdCLM.contDiff.contDiffOn.comp
    ((hM.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ h=>h)) (fun _ _=>mem_univ _)

def nativeBishopScaledDiskMobiusComplexDerivative (p a : ℝ) (w : ℂ) : ℂ :=
  (a:ℂ)*((1-(p:ℂ)^2)/(denom p w)^2)

theorem native_bishop_scaled_mobius_hasFDerivAt (p a : ℝ) (z : P)
    (hz : z∈nativeBishopDiskMobiusDomain p) :
    HasFDerivAt (nativeBishopScaledDiskMobius p a)
      (nativeCayleyProdMultiplier (nativeBishopScaledDiskMobiusComplexDerivative p a (Complex.equivRealProdCLM.symm z))) z := by
  let w := Complex.equivRealProdCLM.symm z
  have hN := (hasDerivAt_id w).sub_const (p:ℂ)
  have hD := native_cayley_denom_hasDerivAt p w
  have hM := hN.div hD (show denom p w≠0 from hz)
  have he : (1:ℂ)*denom p w-(id w-(p:ℂ))*(-(p:ℂ))=1-(p:ℂ)^2 := by
    unfold nativeCayleyDenom id
    ring
  rw [he] at hM
  have hA : HasDerivAt (fun w=> (a:ℂ)*nativeBishopUnitMobius p w)
      (nativeBishopScaledDiskMobiusComplexDerivative p a w) w := hM.const_mul (a:ℂ)
  let B := ((ContinuousLinearMap.toSpanSingleton ℂ
    (nativeBishopScaledDiskMobiusComplexDerivative p a w)).restrictScalars ℝ)
  have hAC : HasFDerivAt (fun x : ℂ=>(a:ℂ)*nativeBishopUnitMobius p x) B w :=
    hA.hasFDerivAt.restrictScalars ℝ
  have hInner : HasFDerivAt ((fun x : ℂ=>(a:ℂ)*nativeBishopUnitMobius p x)∘Complex.equivRealProdCLM.symm)
      (B.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap) z :=
    HasFDerivAt.comp z hAC Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z hInner

#print axioms native_bishop_mobius_disk_domain_contains_closed
#print axioms native_bishop_mobius_true_norm_difference
#print axioms native_bishop_mobius_true_inverse
#print axioms native_bishop_scaled_mobius_true_closed_and_circle
#print axioms native_bishop_scaled_mobius_cartesian_smooth
#print axioms native_bishop_scaled_mobius_hasFDerivAt
end CannasHarness.Smooth.Ch11HoferNativeBubble
