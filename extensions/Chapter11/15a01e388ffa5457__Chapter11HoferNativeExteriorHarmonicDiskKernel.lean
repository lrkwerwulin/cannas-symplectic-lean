import CannasHarness.Chapter11HoferNativeRoundDiskDirichletGreen

/-! Actual exterior-pole harmonic test in the original real plane,
using the true Cartesian identification with ℂ. Smoothness and
harmonicity are verified away from the pole, with no singular
test involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Filter Set Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "l" => nativeCylinderPartial

def nativeHoferExteriorPoleDomain (z : ℂ) : Set P := {y|z-cx y≠0}
def nativeHoferExteriorHerglotz (z v : ℂ) : ℂ := (z+v)/(z-v)
def nativeHoferExteriorHerglotzPair (z : ℂ) (y : P) : P :=
  CE (nativeHoferExteriorHerglotz z (cx y))
def nativeHoferExteriorDiskTest (z : ℂ) (y : P) : ℝ := (nativeHoferExteriorHerglotzPair z y).1
def nativeHoferExteriorDiskCompanion (z : ℂ) (y : P) : ℝ := (nativeHoferExteriorHerglotzPair z y).2

theorem native_hofer_exterior_pole_domain_open (z : ℂ) :
    IsOpen (nativeHoferExteriorPoleDomain z) :=
  isOpen_ne_fun (continuous_const.sub Complex.equivRealProdCLM.symm.continuous) continuous_const

theorem native_hofer_exterior_pole_avoids_closed_disk
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) :
    nativeHoferRoundClosedDisk r⊆nativeHoferExteriorPoleDomain z := by
  intro y hy
  have hyR : nativeHoferRadiusSq y≤r^2 := hy
  have hNorm : ‖cx y‖≤r :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp ((native_round_radius_sq_of_prod y) ▸ hyR)
  exact sub_ne_zero.mpr (by intro h; rw [h] at hz; exact hz.not_ge hNorm)

theorem native_hofer_exterior_disk_test_exact_ratio (z : ℂ) (y : P) :
    nativeHoferExteriorDiskTest z y=(‖z‖^2-‖cx y‖^2)/‖z-cx y‖^2 := by
  let v := cx y
  change ((z+v)/(z-v)).re=(‖z‖^2-‖v‖^2)/‖z-v‖^2
  rw [Complex.div_re,←add_div,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
    ←Complex.normSq_eq_norm_sq,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  congr 1
  simp only [Complex.normSq_apply]
  ring

theorem native_hofer_exterior_disk_test_positive_on_closed_disk
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) {y : P} (hy : y∈nativeHoferRoundClosedDisk r) :
    0<nativeHoferExteriorDiskTest z y := by
  have hyR : nativeHoferRadiusSq y≤r^2 := hy
  have hY : ‖cx y‖≤r :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp ((native_round_radius_sq_of_prod y) ▸ hyR)
  have hD : z-cx y≠0 := native_hofer_exterior_pole_avoids_closed_disk hr hz hy
  rw [native_hofer_exterior_disk_test_exact_ratio]
  exact div_pos (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hY.trans_lt hz)))
    (sq_pos_of_pos (norm_pos_iff.mpr hD))

private theorem native_hofer_exterior_herglotz_complex_hasDerivAt
    (z v : ℂ) (hv : z-v≠0) :
    HasDerivAt (nativeHoferExteriorHerglotz z) (2*z/(z-v)^2) v := by
  have hN := (hasDerivAt_id v).const_add z
  have hD := (hasDerivAt_id v).const_sub z
  have h := hN.div hD hv
  change HasDerivAt (nativeHoferExteriorHerglotz z)
    ((1*(z-v)-(z+v)*(-1))/(z-v)^2) v at h
  have he : 1*(z-v)-(z+v)*(-1)=2*z := by ring
  rwa [he] at h

private theorem native_hofer_exterior_herglotz_pair_smooth (z : ℂ) :
    ContDiffOn ℝ ∞ (nativeHoferExteriorHerglotzPair z) (nativeHoferExteriorPoleDomain z) := by
  have hc : ContDiffOn ℂ ∞ (nativeHoferExteriorHerglotz z) {v : ℂ|z-v≠0} :=
    (contDiff_const.add contDiff_id).contDiffOn.div
      (contDiff_const.sub contDiff_id).contDiffOn (fun _ h=>h)
  exact Complex.equivRealProdCLM.contDiff.contDiffOn.comp
    ((hc.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ h=>h))
    (fun _ _=>mem_univ _)

theorem native_hofer_exterior_disk_test_smooth (z : ℂ) :
    ContDiffOn ℝ ∞ (nativeHoferExteriorDiskTest z) (nativeHoferExteriorPoleDomain z) :=
  (native_hofer_exterior_herglotz_pair_smooth z).fst

private theorem native_hofer_exterior_herglotz_pair_hasFDerivAt
    (z : ℂ) (y : P) (hy : y∈nativeHoferExteriorPoleDomain z) :
    HasFDerivAt (nativeHoferExteriorHerglotzPair z)
      (nativeCayleyProdMultiplier (2*z/(z-cx y)^2)) y := by
  have hd := ((native_hofer_exterior_herglotz_complex_hasDerivAt z (cx y) hy).hasFDerivAt).restrictScalars ℝ
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp y (hd.comp y Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)

theorem native_hofer_exterior_disk_true_signed_CR
    (z : ℂ) (y : P) (hy : y∈nativeHoferExteriorPoleDomain z) :
    l (nativeHoferExteriorDiskTest z) domainS y=l (nativeHoferExteriorDiskCompanion z) domainT y ∧
    l (nativeHoferExteriorDiskTest z) domainT y= -(l (nativeHoferExteriorDiskCompanion z) domainS y) := by
  let A := nativeCayleyProdMultiplier (2*z/(z-cx y)^2)
  have hF : HasFDerivAt (nativeHoferExteriorHerglotzPair z) A y :=
    native_hofer_exterior_herglotz_pair_hasFDerivAt z y hy
  have hR := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp y hF).fderiv
  have hI := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp y hF).fderiv
  change fderiv ℝ (nativeHoferExteriorDiskTest z) y=_ at hR
  change fderiv ℝ (nativeHoferExteriorDiskCompanion z) y=_ at hI
  have hTurn : A domainT=nativeHoferQuarterTurn (A domainS) :=
    (native_cayley_prod_multiplier_columns (2*z/(z-cx y)^2)).2
  unfold nativeCylinderPartial
  rw [hR,hI]
  change (A domainS).1=(A domainT).2 ∧ (A domainT).1= -(A domainS).2
  rw [hTurn]
  exact ⟨rfl,rfl⟩

theorem native_hofer_exterior_disk_test_true_laplacian_zero
    (z : ℂ) (y : P) (hy : y∈nativeHoferExteriorPoleDomain z) :
    nativeCylinderLaplacian (nativeHoferExteriorDiskTest z) y=0 := by
  let U := nativeHoferExteriorPoleDomain z
  let w := nativeHoferExteriorDiskTest z
  let v := nativeHoferExteriorDiskCompanion z
  have hU : IsOpen U := native_hofer_exterior_pole_domain_open z
  have hN := hU.mem_nhds hy
  have cS : l w domainS=ᶠ[𝓝 y] l v domainT :=
    mem_of_superset hN (fun q hq=>(native_hofer_exterior_disk_true_signed_CR z q hq).1)
  have cT : l w domainT=ᶠ[𝓝 y] -(l v domainS) :=
    mem_of_superset hN (fun q hq=>(native_hofer_exterior_disk_true_signed_CR z q hq).2)
  have hV : ContDiffOn ℝ ∞ v U := (native_hofer_exterior_herglotz_pair_smooth z).snd
  have hv := (hV y hy).contDiffAt hN
  have hSecond := hv.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hVD : ContDiffOn ℝ ∞ (fderiv ℝ v) U :=
    hV.fderiv_of_isOpen hU (show (∞:ℕ∞ω)+1≤∞ by simp)
  have hDiff := ((hVD y hy).contDiffAt hN).differentiableAt (by simp)
  have hL (e d : P) : fderiv ℝ (l v e) y d=fderiv ℝ (fderiv ℝ v) y d e := by
    let L := ContinuousLinearMap.apply ℝ ℝ e
    have h := (L.hasFDerivAt.comp y hDiff.hasFDerivAt).fderiv
    have h' := congrArg (fun Q : P→L[ℝ]ℝ=>Q d) h
    exact h'
  change fderiv ℝ (l w domainS) y domainS+fderiv ℝ (l w domainT) y domainT=0
  rw [cS.fderiv_eq,cT.fderiv_eq,fderiv_neg,neg_apply,hL,hL,hSecond.eq domainS domainT,add_neg_cancel]

#print axioms native_hofer_exterior_pole_avoids_closed_disk
#print axioms native_hofer_exterior_disk_test_exact_ratio
#print axioms native_hofer_exterior_disk_test_positive_on_closed_disk
#print axioms native_hofer_exterior_disk_test_smooth
#print axioms native_hofer_exterior_disk_true_signed_CR
#print axioms native_hofer_exterior_disk_test_true_laplacian_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
