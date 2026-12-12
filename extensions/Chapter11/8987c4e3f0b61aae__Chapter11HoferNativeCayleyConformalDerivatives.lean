import CannasHarness.Chapter11HoferNativeCayleyRoundCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Actual holomorphic and native real derivatives of the rational
charts. The nonvanishing complex multiplier gives the quarter-turn
relation of true Cartesian derivative columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
noncomputable section
open Set Complex Function
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeCayleyRescaledDeriv (q : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  q/(nativeCayleyDenom c w)^2

def nativeCayleyWorldDeriv (r ρ : ℝ) (q w : ℂ) : ℂ :=
  (ρ:ℂ)*nativeCayleyRescaledDeriv q (nativeCayleyScale r ρ) w

def nativeCayleyProdMultiplier (d : ℂ) : P→L[ℝ]P :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).comp
      Complex.equivRealProdCLM.symm.toContinuousLinearMap)

theorem native_cayley_prod_multiplier_apply (d : ℂ) (v : P) :
    nativeCayleyProdMultiplier d v=CE (Complex.equivRealProdCLM.symm v*d) := rfl

theorem native_cayley_denom_hasDerivAt (c : ℝ) (z : ℂ) :
    HasDerivAt (nativeCayleyDenom c) (-(c:ℂ)) z := by
  have h := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (c:ℂ))
  change HasDerivAt (nativeCayleyDenom c) (0-(c:ℂ)*1) z at h
  rwa [mul_one,zero_sub] at h

theorem native_cayley_rescaled_hasDerivAt (q : ℂ) (h c : ℝ) (z : ℂ)
    (hz : nativeCayleyDenom c z≠0) :
    HasDerivAt (nativeCayleyRescaled q h c) (nativeCayleyRescaledDeriv q c z) z := by
  have hDiv := (hasDerivAt_id z).div (native_cayley_denom_hasDerivAt c z) hz
  have heq : (1:ℂ)*nativeCayleyDenom c z-id z*(-(c:ℂ))=1 := by
    unfold nativeCayleyDenom id
    ring
  rw [heq] at hDiv
  have hR := ((hasDerivAt_const z (h:ℂ)).add hDiv).const_mul q
  change HasDerivAt (nativeCayleyRescaled q h c) (q*(0+1/(nativeCayleyDenom c z)^2)) z at hR
  rw [zero_add,←mul_div_assoc,mul_one] at hR
  exact hR

theorem native_unit_cayley_hasDerivAt (c : ℝ) (z : ℂ) (hz : nativeCayleyDenom c z≠0) :
    HasDerivAt (nativeUnitCayley c) ((2*(c:ℂ))/(nativeCayleyDenom c z)^2) z := by
  have hNum : HasDerivAt (fun w : ℂ=>1+(c:ℂ)*w) (c:ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (c:ℂ)).const_add 1
  have h := hNum.div (native_cayley_denom_hasDerivAt c z) hz
  have heq : (c:ℂ)*nativeCayleyDenom c z-(1+(c:ℂ)*z)*(-(c:ℂ))=2*(c:ℂ) := by
    unfold nativeCayleyDenom
    ring
  rwa [heq] at h

theorem native_cayley_world_hasDerivAt {r ρ : ℝ} (hr : 0<r) (q z : ℂ)
    (hz : nativeCayleyDenom (nativeCayleyScale r ρ) z≠0) :
    HasDerivAt (nativeCayleyWorld r ρ q) (nativeCayleyWorldDeriv r ρ q z) z := by
  let c := nativeCayleyScale r ρ
  have h := (native_unit_cayley_hasDerivAt c z hz).const_mul (q*(r:ℂ))
  have hC : (r:ℂ)*(2*(c:ℂ))=(ρ:ℂ) := by
    have heq : r*(2*c)=ρ := by dsimp only [c,nativeCayleyScale]; field_simp [hr.ne']
    exact_mod_cast heq
  have heq : q*(r:ℂ)*((2*(c:ℂ))/(nativeCayleyDenom c z)^2)=
      (ρ:ℂ)*(q/(nativeCayleyDenom c z)^2) := by
    linear_combination (q/(nativeCayleyDenom c z)^2)*hC
  rw [heq] at h
  exact h

theorem native_unit_cayley_inverse_smooth {c : ℝ} (hc : 0<c) :
    ContDiffOn ℂ ∞ (nativeUnitCayleyInverse c) {z : ℂ|z+1≠0} :=
  (contDiff_id.sub contDiff_const).contDiffOn.div
    (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
    (fun _ hz=>mul_ne_zero (ofReal_ne_zero.mpr hc.ne') hz)

theorem native_cayley_world_smooth (r ρ : ℝ) (q : ℂ) :
    ContDiffOn ℂ ∞ (nativeCayleyWorld r ρ q) {z : ℂ|nativeCayleyDenom (nativeCayleyScale r ρ) z≠0} :=
  contDiffOn_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.div
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn (fun _ hz=>hz))

theorem native_cayley_cartesian_chart_smooth (r ρ : ℝ) (q : ℂ) :
    ContDiffOn ℝ ∞ (nativeCayleyDiskChart r ρ q)
      (Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ|nativeCayleyDenom (nativeCayleyScale r ρ) z≠0}) :=
  Complex.equivRealProdCLM.contDiff.contDiffOn.comp
    (((native_cayley_world_smooth r ρ q).restrict_scalars ℝ).comp
      Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ h=>h)) (fun _ _=>mem_univ _)

theorem native_cayley_cartesian_rescaled_hasFDerivAt (q : ℂ) (h c : ℝ) (z : P)
    (hz : nativeCayleyDenom c (Complex.equivRealProdCLM.symm z)≠0) :
    HasFDerivAt (nativeCayleyDiskRescaled q h c)
      (nativeCayleyProdMultiplier (nativeCayleyRescaledDeriv q c (Complex.equivRealProdCLM.symm z))) z := by
  have hd := (native_cayley_rescaled_hasDerivAt q h c (Complex.equivRealProdCLM.symm z) hz).hasFDerivAt.restrictScalars ℝ
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
    (hd.comp z Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)

theorem native_cayley_cartesian_chart_hasFDerivAt {r ρ : ℝ} (hr : 0<r) (q : ℂ) (z : P)
    (hz : nativeCayleyDenom (nativeCayleyScale r ρ) (Complex.equivRealProdCLM.symm z)≠0) :
    HasFDerivAt (nativeCayleyDiskChart r ρ q)
      (nativeCayleyProdMultiplier (nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z))) z := by
  have hd := (native_cayley_world_hasDerivAt hr q (Complex.equivRealProdCLM.symm z) hz).hasFDerivAt.restrictScalars ℝ
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
    (hd.comp z Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)

theorem native_cayley_prod_multiplier_columns (d : ℂ) :
    nativeCayleyProdMultiplier d domainS=CE d ∧
    nativeCayleyProdMultiplier d domainT=nativeHoferQuarterTurn (nativeCayleyProdMultiplier d domainS) := by
  have hS : Complex.equivRealProdCLM.symm domainS=1 := by simp [domainS,Complex.equivRealProdCLM_symm_apply]
  have hT : Complex.equivRealProdCLM.symm domainT=Complex.I := by simp [domainT,Complex.equivRealProdCLM_symm_apply]
  rw [native_cayley_prod_multiplier_apply,native_cayley_prod_multiplier_apply,hS,hT,one_mul]
  exact ⟨rfl,by ext <;> simp [nativeHoferQuarterTurn,Complex.mul_re,Complex.mul_im]⟩

theorem native_cayley_world_deriv_nonzero {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q z : ℂ}
    (hq : ‖q‖=1) (hz : z.re≤0) : nativeCayleyWorldDeriv r ρ q z≠0 := by
  have hQ : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hd := native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le hz
  exact mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (div_ne_zero hQ (pow_ne_zero _ hd))

#print axioms native_cayley_rescaled_hasDerivAt
#print axioms native_cayley_world_hasDerivAt
#print axioms native_cayley_cartesian_chart_smooth
#print axioms native_cayley_cartesian_chart_hasFDerivAt
#print axioms native_cayley_cartesian_rescaled_hasFDerivAt
#print axioms native_cayley_prod_multiplier_columns
#print axioms native_cayley_world_deriv_nonzero
end CannasHarness.Smooth.Ch11HoferNativeBubble
