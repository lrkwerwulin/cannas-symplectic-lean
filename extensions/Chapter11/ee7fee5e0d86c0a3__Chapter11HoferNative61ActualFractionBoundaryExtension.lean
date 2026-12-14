import CannasHarness.Chapter11HoferNativeCayleyConformalDerivatives

/-! A genuine holomorphic nonsingular linear fraction sending the open
disk into itself cannot develop a pole at the true boundary.
Open-disk surjectivity and algebraic injectivity then force the
actual closed extension to preserve the genuine unit circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Metric Topology Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeHofer61ComplexOpenDisk : Set ℂ := {z | ‖z‖<1}

def nativeHofer61ComplexClosedDisk : Set ℂ := {z | ‖z‖≤1}

def nativeHofer61ComplexBoundary : Set ℂ := {z | ‖z‖=1}

def nativeHofer61ComplexFraction (a b c e z : ℂ) : ℂ := (a*z+b)/(c*z+e)

theorem native_hofer_61_actual_complex_disk_open_closure :
    closure nativeHofer61ComplexOpenDisk=nativeHofer61ComplexClosedDisk := by
  have hO : nativeHofer61ComplexOpenDisk=Metric.ball (0:ℂ) 1 := by
    ext z
    change ‖z‖<1↔dist z (0:ℂ)<1
    rw [dist_zero_right]
  have hK : nativeHofer61ComplexClosedDisk=Metric.closedBall (0:ℂ) 1 := by
    ext z
    change ‖z‖≤1↔dist z (0:ℂ)≤1
    rw [dist_zero_right]
  rw [hO,hK,closure_ball _ one_ne_zero]

theorem native_hofer_61_actual_fraction_no_closed_pole_of_open_disk_map
    {a b c e : ℂ} (hdet : a*e-b*c≠0)
    (hP : ∀ z∈nativeHofer61ComplexOpenDisk,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e)
      nativeHofer61ComplexOpenDisk nativeHofer61ComplexOpenDisk) :
    ∀ z∈nativeHofer61ComplexClosedDisk,c*z+e≠0 ∧ ‖a*z+b‖≤‖c*z+e‖ := by
  have hcL : Continuous (fun z : ℂ=>a*z+b) := (continuous_const.mul continuous_id).add continuous_const
  have hcR : Continuous (fun z : ℂ=>c*z+e) := (continuous_const.mul continuous_id).add continuous_const
  have hO : nativeHofer61ComplexOpenDisk⊆{z : ℂ | ‖a*z+b‖≤‖c*z+e‖} := by
    intro z hz
    have h := hMap hz
    change ‖(a*z+b)/(c*z+e)‖<1 at h
    rw [norm_div] at h
    exact ((div_lt_one (norm_pos_iff.mpr (hP z hz))).mp h).le
  have hK : nativeHofer61ComplexClosedDisk⊆{z : ℂ | ‖a*z+b‖≤‖c*z+e‖} := by
    rw [←native_hofer_61_actual_complex_disk_open_closure]
    exact closure_minimal hO (isClosed_le hcL.norm hcR.norm)
  intro z hz
  have hQ : ‖a*z+b‖≤‖c*z+e‖ := hK hz
  refine ⟨?_,hQ⟩
  intro he
  rw [he,norm_zero] at hQ
  have hN : a*z+b=0 := norm_eq_zero.mp (le_antisymm hQ (norm_nonneg _))
  apply hdet
  calc
    a*e-b*c=a*(c*z+e)-(a*z+b)*c := by ring
    _=0 := by rw [he,hN,mul_zero,zero_mul,sub_zero]

theorem native_hofer_61_nondegenerate_actual_fraction_injOn
    {a b c e : ℂ} (hdet : a*e-b*c≠0) (S : Set ℂ)
    (hP : ∀ z∈S,c*z+e≠0) :
    InjOn (nativeHofer61ComplexFraction a b c e) S := by
  intro z hz w hw h
  change (a*z+b)/(c*z+e)=(a*w+b)/(c*w+e) at h
  have hE := (div_eq_div_iff (hP z hz) (hP w hw)).mp h
  have hD : (a*e-b*c)*(z-w)=0 := by linear_combination hE
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_left hdet)

theorem native_hofer_61_actual_fraction_continuous_on_no_pole_set
    {a b c e : ℂ} (S : Set ℂ) (hP : ∀ z∈S,c*z+e≠0) :
    ContinuousOn (nativeHofer61ComplexFraction a b c e) S := by
  have hcL : Continuous (fun z : ℂ=>a*z+b) := (continuous_const.mul continuous_id).add continuous_const
  have hcR : Continuous (fun z : ℂ=>c*z+e) := (continuous_const.mul continuous_id).add continuous_const
  exact hcL.continuousOn.div hcR.continuousOn hP

theorem native_hofer_61_open_fraction_automorphism_actual_boundary_conditions
    {a b c e : ℂ} (hdet : a*e-b*c≠0)
    (hP : ∀ z∈nativeHofer61ComplexOpenDisk,c*z+e≠0)
    (hMap : MapsTo (nativeHofer61ComplexFraction a b c e)
      nativeHofer61ComplexOpenDisk nativeHofer61ComplexOpenDisk)
    (hSurj : SurjOn (nativeHofer61ComplexFraction a b c e)
      nativeHofer61ComplexOpenDisk nativeHofer61ComplexOpenDisk) :
    let F := nativeHofer61ComplexFraction a b c e
    (∀ z∈nativeHofer61ComplexClosedDisk,c*z+e≠0) ∧
      ContinuousOn F nativeHofer61ComplexClosedDisk ∧ InjOn F nativeHofer61ComplexClosedDisk ∧
      MapsTo F nativeHofer61ComplexClosedDisk nativeHofer61ComplexClosedDisk ∧
      MapsTo F nativeHofer61ComplexBoundary nativeHofer61ComplexBoundary := by
  let F := nativeHofer61ComplexFraction a b c e
  have hA := native_hofer_61_actual_fraction_no_closed_pole_of_open_disk_map hdet hP hMap
  have hP' (z : ℂ) (hz : z∈nativeHofer61ComplexClosedDisk) : c*z+e≠0 := (hA z hz).1
  have hI : InjOn F nativeHofer61ComplexClosedDisk :=
    native_hofer_61_nondegenerate_actual_fraction_injOn hdet _ hP'
  have hM : MapsTo F nativeHofer61ComplexClosedDisk nativeHofer61ComplexClosedDisk := by
    intro z hz
    change ‖(a*z+b)/(c*z+e)‖≤1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hP' z hz))).mpr (hA z hz).2
  refine ⟨hP',native_hofer_61_actual_fraction_continuous_on_no_pole_set _ hP',hI,hM,?_⟩
  intro z hz
  change ‖z‖=1 at hz
  have hzK : z∈nativeHofer61ComplexClosedDisk := hz.le
  change ‖F z‖=1
  have hfK : ‖F z‖≤1 := hM hzK
  by_contra h
  have hfO : F z∈nativeHofer61ComplexOpenDisk := lt_of_le_of_ne hfK h
  obtain ⟨w,hw,hEq⟩ := hSurj hfO
  have hw' : ‖w‖<1 := hw
  have hW : w=z := hI (show w∈nativeHofer61ComplexClosedDisk from hw'.le) hzK hEq
  exact (ne_of_lt hw') ((congrArg norm hW).trans hz)

#print axioms native_hofer_61_actual_complex_disk_open_closure
#print axioms native_hofer_61_actual_fraction_no_closed_pole_of_open_disk_map
#print axioms native_hofer_61_nondegenerate_actual_fraction_injOn
#print axioms native_hofer_61_open_fraction_automorphism_actual_boundary_conditions
end CannasHarness.Smooth.Ch11HoferNativeBubble
