import CannasHarness.Chapter11HoferNativeBoundaryHalfPlaneExtraction
import Mathlib.Analysis.Complex.Basic

/-! The actual rational Cayley chart, with inverse on the open disk
and on the boundary minus one explicit antipode. No reflection or
map compactness is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Set Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeCayleyLeft : Set ℂ := {z|z.re<0}
def nativeCayleyClosedLeft : Set ℂ := {z|z.re≤0}
def nativeCayleyAxis : Set ℂ := {z|z.re=0}
def nativeCayleyDenom (c : ℝ) (z : ℂ) : ℂ := 1-(c:ℂ)*z
def nativeUnitCayley (c : ℝ) (z : ℂ) : ℂ := (1+(c:ℂ)*z)/nativeCayleyDenom c z
def nativeUnitCayleyInverse (c : ℝ) (v : ℂ) : ℂ := (v-1)/((c:ℂ)*(v+1))

theorem native_cayley_denominator_re {c : ℝ} (hc : 0≤c) {z : ℂ} (hz : z.re≤0) :
    1≤(nativeCayleyDenom c z).re := by
  simp only [nativeCayleyDenom,sub_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith [mul_nonpos_of_nonneg_of_nonpos hc hz]

theorem native_cayley_denominator_ne_zero {c : ℝ} (hc : 0≤c) {z : ℂ} (hz : z.re≤0) :
    nativeCayleyDenom c z≠0 := by
  intro h
  have hn := native_cayley_denominator_re hc hz
  rw [h,zero_re] at hn
  norm_num at hn

theorem native_cayley_sq_difference (c : ℝ) (z : ℂ) :
    normSq (1+(c:ℂ)*z)-normSq (nativeCayleyDenom c z)=4*c*z.re := by
  rw [normSq_apply,normSq_apply]
  simp only [nativeCayleyDenom,add_re,sub_re,add_im,sub_im,one_re,one_im,
    mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
  ring

theorem native_cayley_norm_lt_one_iff {c : ℝ} (hc : 0<c) (z : ℂ)
    (hz : nativeCayleyDenom c z≠0) : ‖nativeUnitCayley c z‖<1 ↔ z.re<0 := by
  have hD : 0<normSq (nativeCayleyDenom c z) := normSq_pos.mpr hz
  rw [← sq_lt_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num),one_pow,
    ← normSq_eq_norm_sq,nativeUnitCayley,normSq_div,div_lt_iff₀ hD,one_mul,
    ← sub_neg,native_cayley_sq_difference]
  have hP : 0<4*c := mul_pos (by norm_num) hc
  exact ⟨fun h=>lt_of_not_ge (fun hn=>h.not_ge (mul_nonneg hP.le hn)),
    mul_neg_of_pos_of_neg hP⟩

theorem native_cayley_norm_eq_one_iff {c : ℝ} (hc : 0<c) (z : ℂ)
    (hz : nativeCayleyDenom c z≠0) : ‖nativeUnitCayley c z‖=1 ↔ z.re=0 := by
  have hD : 0<normSq (nativeCayleyDenom c z) := normSq_pos.mpr hz
  rw [← sq_eq_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num),one_pow,
    ← normSq_eq_norm_sq,nativeUnitCayley,normSq_div,div_eq_iff hD.ne',one_mul,
    ← sub_eq_zero,native_cayley_sq_difference,mul_eq_zero]
  simp [hc.ne']

theorem native_cayley_nonantipodal {c : ℝ} (z : ℂ) (hz : nativeCayleyDenom c z≠0) :
    nativeUnitCayley c z+1≠0 := by
  have heq : nativeUnitCayley c z+1=2/nativeCayleyDenom c z := by
    unfold nativeUnitCayley
    field_simp [hz]
    norm_num [nativeCayleyDenom]
  rw [heq]
  exact div_ne_zero (by norm_num) hz

theorem native_cayley_left_inverse {c : ℝ} (hc : 0<c) (z : ℂ)
    (hz : nativeCayleyDenom c z≠0) : nativeUnitCayleyInverse c (nativeUnitCayley c z)=z := by
  have hc₀ : (c:ℂ)≠0 := ofReal_ne_zero.mpr hc.ne'
  apply (div_eq_iff (mul_ne_zero hc₀ (native_cayley_nonantipodal z hz))).mpr
  unfold nativeUnitCayley
  field_simp [hz]
  unfold nativeCayleyDenom
  ring

theorem native_cayley_inverse_denominator {c : ℝ} (hc : 0<c) (v : ℂ)
    (hv : v+1≠0) : nativeCayleyDenom c (nativeUnitCayleyInverse c v)=2/(v+1) := by
  have hc₀ : (c:ℂ)≠0 := ofReal_ne_zero.mpr hc.ne'
  unfold nativeUnitCayleyInverse nativeCayleyDenom
  field_simp [hv,hc₀]
  ring

theorem native_cayley_right_inverse {c : ℝ} (hc : 0<c) (v : ℂ)
    (hv : v+1≠0) : nativeUnitCayley c (nativeUnitCayleyInverse c v)=v := by
  have hc₀ : (c:ℂ)≠0 := ofReal_ne_zero.mpr hc.ne'
  have hD : nativeCayleyDenom c (nativeUnitCayleyInverse c v)≠0 := by
    rw [native_cayley_inverse_denominator hc v hv]
    exact div_ne_zero (by norm_num) hv
  unfold nativeUnitCayley
  apply (div_eq_iff hD).mpr
  rw [native_cayley_inverse_denominator hc v hv]
  unfold nativeUnitCayleyInverse
  field_simp [hv,hc₀]
  ring

theorem native_unit_cayley_bijective_open {c : ℝ} (hc : 0<c) :
    BijOn (nativeUnitCayley c) nativeCayleyLeft {v|‖v‖<1} := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact (native_cayley_norm_lt_one_iff hc z (native_cayley_denominator_ne_zero hc.le
      (show z.re<0 from hz).le)).mpr hz
  · intro z hz w hw h
    rw [← native_cayley_left_inverse hc z (native_cayley_denominator_ne_zero hc.le
      (show z.re<0 from hz).le),← native_cayley_left_inverse hc w (native_cayley_denominator_ne_zero hc.le
      (show w.re<0 from hw).le),h]
  · intro v hv
    have hm : v+1≠0 := by
      intro hz
      have heq : v= -(1:ℂ) := eq_neg_of_add_eq_zero_left hz
      have h : ‖v‖<1 := hv
      rw [heq,norm_neg,norm_one] at h
      exact (lt_irrefl _) h
    let z := nativeUnitCayleyInverse c v
    have hV : nativeUnitCayley c z=v := native_cayley_right_inverse hc v hm
    have hD : nativeCayleyDenom c z≠0 := by
      rw [show nativeCayleyDenom c z=2/(v+1) from native_cayley_inverse_denominator hc v hm]
      exact div_ne_zero (by norm_num) hm
    exact ⟨z,(native_cayley_norm_lt_one_iff hc z hD).mp
      (show ‖nativeUnitCayley c z‖<1 from hV.symm ▸ hv),hV⟩

theorem native_unit_cayley_bijective_axis {c : ℝ} (hc : 0<c) :
    BijOn (nativeUnitCayley c) nativeCayleyAxis {v|‖v‖=1 ∧ v+1≠0} := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hD := native_cayley_denominator_ne_zero hc.le (show z.re=0 from hz).le
    exact ⟨(native_cayley_norm_eq_one_iff hc z hD).mpr hz,native_cayley_nonantipodal z hD⟩
  · intro z hz w hw h
    rw [← native_cayley_left_inverse hc z (native_cayley_denominator_ne_zero hc.le
      (show z.re=0 from hz).le),← native_cayley_left_inverse hc w (native_cayley_denominator_ne_zero hc.le
      (show w.re=0 from hw).le),h]
  · rintro v ⟨hv,hn⟩
    let z := nativeUnitCayleyInverse c v
    have hV : nativeUnitCayley c z=v := native_cayley_right_inverse hc v hn
    have hD : nativeCayleyDenom c z≠0 := by
      rw [show nativeCayleyDenom c z=2/(v+1) from native_cayley_inverse_denominator hc v hn]
      exact div_ne_zero (by norm_num) hn
    exact ⟨z,(native_cayley_norm_eq_one_iff hc z hD).mp (hV.symm ▸ hv),hV⟩

#print axioms native_cayley_norm_lt_one_iff
#print axioms native_cayley_norm_eq_one_iff
#print axioms native_cayley_left_inverse
#print axioms native_cayley_right_inverse
#print axioms native_unit_cayley_bijective_open
#print axioms native_unit_cayley_bijective_axis
end CannasHarness.Smooth.Ch11HoferNativeBubble
