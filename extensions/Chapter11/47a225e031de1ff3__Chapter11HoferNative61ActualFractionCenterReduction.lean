import CannasHarness.Chapter11HoferNative61ActualFractionFixZeroRotation
import CannasHarness.Chapter11HoferNative61StandardMobiusGeometry

/-! Prove that an arbitrary genuine nonsingular complex fraction
automorphism of the actual open disk is on its entire canonical
closed extension exactly one standard center-and-phase map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Complex Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "O" => nativeHofer61ComplexOpenDisk
local notation "K" => nativeHofer61ComplexClosedDisk
local notation "S" => nativeHofer61ComplexBoundary

theorem native_hofer_61_actual_fraction_postshift_coefficients
    (a b c e p : ℂ) (hp : ‖p‖<1)
    (hP : ∀ z∈K,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e) K K) :
    let F := nativeHofer61ComplexFraction a b c e
    let G := nativeHofer61ComplexFraction (a-p*c) (b-p*e) (c-star p*a) (e-star p*b)
    (a-p*c)*(e-star p*b)-(b-p*e)*(c-star p*a)=(1-star p*p)*(a*e-b*c) ∧
    (∀ z∈K,(c-star p*a)*z+(e-star p*b)≠0) ∧
    EqOn (nativeHofer61DiskShift p ∘ F) G K := by
  let F := nativeHofer61ComplexFraction a b c e
  let G := nativeHofer61ComplexFraction (a-p*c) (b-p*e) (c-star p*a) (e-star p*b)
  have hD (z : ℂ) (hz : z∈K) : (c-star p*a)*z+(e-star p*b)=
      (c*z+e)*nativeHofer61DiskDen p (F z) := by
    have hQ : (c*z+e)*(star p*((a*z+b)/(c*z+e)))=star p*(a*z+b) := by
      calc
        _=star p*(((a*z+b)/(c*z+e))*(c*z+e)) := by ring
        _=_ := by rw [div_mul_cancel₀ _ (hP z hz)]
    change _=(c*z+e)*(1-star p*((a*z+b)/(c*z+e)))
    rw [mul_sub,mul_one,hQ]
    ring
  have hN (z : ℂ) (hz : z∈K) : (a-p*c)*z+(b-p*e)=(c*z+e)*(F z-p) := by
    change _=(c*z+e)*((a*z+b)/(c*z+e)-p)
    rw [mul_sub,mul_comm (c*z+e) ((a*z+b)/(c*z+e)),div_mul_cancel₀ _ (hP z hz)]
    ring
  refine ⟨by ring,?_,?_⟩
  · intro z hz
    rw [hD z hz]
    exact mul_ne_zero (hP z hz) (native_hofer_61_true_disk_denom_nonzero hp (hMap hz))
  · intro z hz
    change (F z-p)/nativeHofer61DiskDen p (F z)=((a-p*c)*z+(b-p*e))/((c-star p*a)*z+(e-star p*b))
    rw [hN z hz,hD z hz,mul_div_mul_left _ _ (hP z hz)]

theorem native_hofer_61_rotation_after_postshift_is_standard_parameter
    {p phase : ℂ} (hPhase : ‖phase‖=1) (z : ℂ) :
    nativeHofer61DiskShift (-p) (phase*z)=
      nativeHofer61StandardMobius (-(star phase*p)) phase z := by
  have hU : phase*star phase=1 := by
    rw [mul_comm phase,native_hofer_61_star_mul_eq_sq_norm,hPhase,one_pow,Complex.ofReal_one]
  let b := -(star phase*p)
  have hB : phase*b= -p := by
    change phase*(-(star phase*p))=_
    rw [mul_neg,←mul_assoc,hU,one_mul]
  have hC : star b= -(phase*star p) := by
    change star (-(star phase*p))=_
    rw [star_neg,star_mul,star_star,mul_comm (star p) phase]
  have hN : phase*z-(-p)=phase*(z-b) := by rw [mul_sub,hB]
  have hD : nativeHofer61DiskDen (-p) (phase*z)=nativeHofer61DiskDen b z := by
    unfold nativeHofer61DiskDen
    rw [hC,star_neg]
    ring
  change (phase*z-(-p))/nativeHofer61DiskDen (-p) (phase*z)=
    phase*((z-b)/nativeHofer61DiskDen b z)
  rw [hN,hD,mul_div_assoc]

theorem native_hofer_61_genuine_open_fraction_has_actual_standard_closed_parameter
    {a b c e : ℂ} (hdet : a*e-b*c≠0) (hP : ∀ z∈O,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e) O O)
    (hSurj : SurjOn (nativeHofer61ComplexFraction a b c e) O O) :
    ∃ center phase : ℂ, ‖center‖<1 ∧ ‖phase‖=1 ∧
      EqOn (nativeHofer61ComplexFraction a b c e) (nativeHofer61StandardMobius center phase) K := by
  let F := nativeHofer61ComplexFraction a b c e
  let p := F 0
  have h0O : (0:ℂ)∈O := by change ‖(0:ℂ)‖<1; simp
  have hp : ‖p‖<1 := hMap h0O
  obtain ⟨hPC,_,_,hFC,hFS⟩ :=
    native_hofer_61_open_fraction_automorphism_actual_boundary_conditions hdet hP hMap hSurj
  let G := nativeHofer61ComplexFraction (a-p*c) (b-p*e) (c-star p*a) (e-star p*b)
  obtain ⟨_,hGP,hFG⟩ := native_hofer_61_actual_fraction_postshift_coefficients a b c e p hp hPC hFC
  have hG0 : G 0=0 := by
    have h0K : (0:ℂ)∈K := (show ‖(0:ℂ)‖<1 from h0O).le
    have h := hFG h0K
    change nativeHofer61DiskShift p p=G 0 at h
    rw [←h,nativeHofer61DiskShift,sub_self,zero_div]
  have hGS : MapsTo G S S := by
    intro z hz
    have hz' : ‖z‖=1 := hz
    have hzK : z∈K := hz'.le
    have hFZ : ‖F z‖=1 := hFS hz
    have h := hFG hzK
    change nativeHofer61DiskShift p (F z)=G z at h
    change ‖G z‖=1
    rw [←h]
    exact (native_hofer_61_true_disk_shift_preserves_radius_conditions hp hFZ.le).2.2 hFZ
  obtain ⟨_,_,hPhase,hRot⟩ :=
    native_hofer_61_actual_fraction_fixing_zero_is_unit_rotation hGP hG0 hGS
  let phase := (a-p*c)/(e-star p*b)
  have hb : ‖-(star phase*p)‖<1 := by
    rw [norm_neg,norm_mul,native_hofer_61_star_norm_eq,show ‖phase‖=1 from hPhase,one_mul]
    exact hp
  refine ⟨-(star phase*p),phase,hb,hPhase,?_⟩
  intro z hz
  have hGz : nativeHofer61DiskShift p (F z)=phase*z := (hFG hz).trans (hRot z)
  have hp' : ‖-p‖<1 := by simpa only [norm_neg] using hp
  have hInv := native_hofer_61_true_disk_shift_inverse hp' (show ‖F z‖≤1 from hFC hz)
  rw [neg_neg,hGz] at hInv
  exact hInv.symm.trans (native_hofer_61_rotation_after_postshift_is_standard_parameter hPhase z)

#print axioms native_hofer_61_actual_fraction_postshift_coefficients
#print axioms native_hofer_61_rotation_after_postshift_is_standard_parameter
#print axioms native_hofer_61_genuine_open_fraction_has_actual_standard_closed_parameter
end CannasHarness.Smooth.Ch11HoferNativeBubble
