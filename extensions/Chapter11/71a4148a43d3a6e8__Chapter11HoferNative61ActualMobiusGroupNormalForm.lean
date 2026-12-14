import CannasHarness.Chapter11HoferNative61ActualFractionCenterReduction
import CannasHarness.Chapter11HoferNative61ActualCartesianMobiusJets

/-! Exact uniqueness and converse of the standard parameters for a
genuine holomorphic linear fraction automorphism of the true disk.
The conclusion is transported to the original Cartesian closed disk
and does not claim any global lifted-gradient minimizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
noncomputable section
open Set Complex Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "O" => nativeHofer61ComplexOpenDisk
local notation "K" => nativeHofer61ComplexClosedDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

theorem native_hofer_61_true_standard_parameter_unique_on_closed_disk
    {b c phase psi : ℂ} (hb : ‖b‖<1) (hc : ‖c‖<1)
    (h : EqOn (nativeHofer61StandardMobius b phase) (nativeHofer61StandardMobius c psi) K)
    (hPsi : ‖psi‖=1) : b=c ∧ phase=psi := by
  have hB : b∈K := hb.le
  have hE : nativeHofer61StandardMobius c psi b=0 := by
    rw [←h hB,nativeHofer61StandardMobius,nativeHofer61DiskShift,sub_self,zero_div,mul_zero]
  have hF : nativeHofer61StandardMobius c psi c=0 := by
    rw [nativeHofer61StandardMobius,nativeHofer61DiskShift,sub_self,zero_div,mul_zero]
  have hL (z : ℂ) (hz : ‖z‖≤1) :=
    (native_hofer_61_standard_mobius_both_exact_disk_inverse hc hPsi hz).1
  have hZ : b=c := by
    have hBC := congrArg (nativeHofer61MobiusPreimage c psi) (hE.trans hF.symm)
    rwa [hL b hb.le,hL c hc.le] at hBC
  subst c
  have hOne : (1:ℂ)∈K := by change ‖(1:ℂ)‖≤1; rw [norm_one]
  have hS : ‖nativeHofer61DiskShift b 1‖=1 :=
    (native_hofer_61_true_disk_shift_preserves_radius_conditions hb (show ‖(1:ℂ)‖≤1 from hOne)).2.2 norm_one
  have hN : nativeHofer61DiskShift b 1≠0 := norm_ne_zero_iff.mp (by rw [hS]; norm_num)
  have hEq := h hOne
  change phase*nativeHofer61DiskShift b 1=psi*nativeHofer61DiskShift b 1 at hEq
  exact ⟨rfl,mul_right_cancel₀ hN hEq⟩

theorem native_hofer_61_true_standard_parameter_is_genuine_holomorphic_fraction
    {center phase : ℂ} (hb : ‖center‖<1) (hPhase : ‖phase‖=1) :
    let a := phase
    let b := -(phase*center)
    let c := -(star center)
    let e := (1:ℂ)
    let F := nativeHofer61ComplexFraction a b c e
    a*e-b*c≠0 ∧ (∀ z∈K,c*z+e≠0) ∧ MapsTo F O O ∧ SurjOn F O O ∧
      F=nativeHofer61StandardMobius center phase ∧
      ∀ z∈K,HasDerivAt F (nativeHofer61MobiusMultiplier center phase z) z := by
  have hGap := native_hofer_61_center_gap_pos hb
  have hph : phase≠0 := norm_ne_zero_iff.mp (by rw [hPhase]; norm_num)
  have hD (z : ℂ) : (-(star center))*z+1=nativeHofer61DiskDen center z := by
    unfold nativeHofer61DiskDen
    ring
  have hF : nativeHofer61ComplexFraction phase (-(phase*center)) (-(star center)) 1=
      nativeHofer61StandardMobius center phase := by
    funext z
    unfold nativeHofer61ComplexFraction nativeHofer61StandardMobius nativeHofer61DiskShift
    have hN : phase*z+(-(phase*center))=phase*(z-center) := by ring
    rw [hD,hN,mul_div_assoc]
  have hdet : phase*1-(-(phase*center))*(-star center)=(phase*(nativeHofer61CenterGap center:ℂ)) := by
    rw [nativeHofer61CenterGap,Complex.ofReal_sub,Complex.ofReal_one,←native_hofer_61_star_mul_eq_sq_norm]
    ring
  refine ⟨by rw [hdet]; exact mul_ne_zero hph (Complex.ofReal_ne_zero.mpr hGap.ne'),
    ?_,?_,?_,hF,?_⟩
  · intro z hz
    rw [hD]
    exact native_hofer_61_true_disk_denom_nonzero hb hz
  · intro z hz
    rw [hF]
    have hz' : ‖z‖<1 := hz
    exact (native_hofer_61_standard_mobius_true_disk_radial_conditions hb hPhase hz'.le).1.2.1 hz'
  · intro q hq
    have hq' : ‖q‖<1 := hq
    obtain ⟨hz,hQ,_,_,_⟩ := native_hofer_61_standard_mobius_derivative_at_true_preimage hb hPhase hq'
    refine ⟨nativeHofer61MobiusPreimage center phase q,hz,?_⟩
    simpa only [hF] using hQ
  · intro z hz
    rw [hF]
    exact native_hofer_61_standard_mobius_complex_actual_derivative _ _ _
      (native_hofer_61_true_disk_denom_nonzero hb hz)

theorem native_hofer_61_true_fraction_automorphism_classified_on_actual_closed_disk
    {a b c e : ℂ} (hdet : a*e-b*c≠0) (hP : ∀ z∈O,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e) O O)
    (hSurj : SurjOn (nativeHofer61ComplexFraction a b c e) O O) :
    let Good := fun (t : Prod ℂ ℂ) => ‖t.1‖<1 ∧ ‖t.2‖=1 ∧
      EqOn (nativeHofer61ComplexFraction a b c e) (nativeHofer61StandardMobius t.1 t.2) K
    ∃ t,Good t ∧ ∀ s,Good s→s=t := by
  obtain ⟨center,phase,hB,hPhase,hF⟩ :=
    native_hofer_61_genuine_open_fraction_has_actual_standard_closed_parameter hdet hP hMap hSurj
  refine ⟨(center,phase),⟨hB,hPhase,hF⟩,?_⟩
  intro t ht
  have hEq : EqOn (nativeHofer61StandardMobius t.1 t.2) (nativeHofer61StandardMobius center phase) K :=
    ht.2.2.symm.trans hF
  obtain ⟨h₁,h₂⟩ := native_hofer_61_true_standard_parameter_unique_on_closed_disk ht.1 hB hEq hPhase
  exact Prod.ext h₁ h₂

theorem native_hofer_61_actual_cartesian_closed_iff_complex (q : P) :
    q∈nativeHoferRoundClosedDisk 1↔Complex.equivRealProdCLM.symm q∈K := by
  change nativeHoferRadiusSq q≤(1:ℝ)^2↔‖Complex.equivRealProdCLM.symm q‖≤1
  rw [native_round_radius_sq_of_prod]
  exact sq_le_sq₀ (norm_nonneg _) zero_le_one

theorem native_hofer_61_true_fraction_automorphism_classified_on_original_cartesian_disk
    {a b c e : ℂ} (hdet : a*e-b*c≠0) (hP : ∀ z∈O,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e) O O)
    (hSurj : SurjOn (nativeHofer61ComplexFraction a b c e) O O) :
    let Good := fun (t : Prod ℂ ℂ) => ‖t.1‖<1 ∧ ‖t.2‖=1 ∧
      EqOn (fun v : P=>CE (nativeHofer61ComplexFraction a b c e (Complex.equivRealProdCLM.symm v)))
        (nativeHofer61CartesianMobius t.1 t.2) (nativeHoferRoundClosedDisk 1)
    ∃ t,Good t ∧ ∀ s,Good s→s=t := by
  obtain ⟨t,ht,hUnique⟩ :=
    native_hofer_61_true_fraction_automorphism_classified_on_actual_closed_disk hdet hP hMap hSurj
  refine ⟨t,⟨ht.1,ht.2.1,?_⟩,?_⟩
  · intro v hv
    exact congrArg (fun z : ℂ=>CE z) (ht.2.2 ((native_hofer_61_actual_cartesian_closed_iff_complex v).mp hv))
  · intro s hs
    apply hUnique s
    refine ⟨hs.1,hs.2.1,?_⟩
    intro z hz
    have hV : CE z∈nativeHoferRoundClosedDisk 1 := by
      apply (native_hofer_61_actual_cartesian_closed_iff_complex (CE z)).mpr
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    have h := hs.2.2 hV
    change CE (nativeHofer61ComplexFraction a b c e (Complex.equivRealProdCLM.symm (CE z)))=
      CE (nativeHofer61StandardMobius s.1 s.2 (Complex.equivRealProdCLM.symm (CE z))) at h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact Complex.equivRealProdCLM.injective h

#print axioms native_hofer_61_true_standard_parameter_unique_on_closed_disk
#print axioms native_hofer_61_true_standard_parameter_is_genuine_holomorphic_fraction
#print axioms native_hofer_61_true_fraction_automorphism_classified_on_actual_closed_disk
#print axioms native_hofer_61_true_fraction_automorphism_classified_on_original_cartesian_disk
end CannasHarness.Smooth.Ch11HoferNativeBubble
