import CannasHarness.Chapter11HoferNativeVariableReflectionJump

/-! A genuine continuous variable family on the actual four-real-
dimensional model. It squares to -1, equals standard at the center,
and is uniformly arbitrarily close on the unit patch but still jumps
upon coefficient reflection at a neighboring edge point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "Z" => P×P

def nativeHoferShearedCoefficient (t : ℝ) : Z→L[ℝ]Z :=
  nativeHoferBoundaryStandardJ+t • nativeHoferTargetConjugation
    -t^2 • ((ContinuousLinearMap.snd ℝ P P).prod (0 : Z→L[ℝ]P))

theorem native_hofer_sheared_coefficient_coordinates (t : ℝ) (w : Z) :
    nativeHoferShearedCoefficient t w=
      ((t*w.1.1-(1+t^2)*w.2.1,t*w.1.2-(1+t^2)*w.2.2),(w.1.1-t*w.2.1,w.1.2-t*w.2.2)) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [nativeHoferShearedCoefficient,sub_apply,add_apply,smul_apply,
      native_hofer_target_conjugation_apply,native_hofer_boundary_standard_J_apply] <;> ring

theorem native_hofer_sheared_coefficient_square (t : ℝ) (w : Z) :
    nativeHoferShearedCoefficient t (nativeHoferShearedCoefficient t w)=-w := by
  rw [native_hofer_sheared_coefficient_coordinates,native_hofer_sheared_coefficient_coordinates]
  apply Prod.ext <;> apply Prod.ext <;> simp <;> ring

theorem native_hofer_sheared_coefficient_continuous : Continuous nativeHoferShearedCoefficient :=
  (continuous_const.add (continuous_id.smul continuous_const)).sub ((continuous_id.pow 2).smul continuous_const)

theorem native_hofer_sheared_coefficient_norm_diff_le (t : ℝ) :
    ‖nativeHoferShearedCoefficient t-nativeHoferBoundaryStandardJ‖≤|t|+t^2 := by
  let K : Z→L[ℝ]Z := nativeHoferTargetConjugation
  let N : Z→L[ℝ]Z := (ContinuousLinearMap.snd ℝ P P).prod (0 : Z→L[ℝ]P)
  let S : Z→L[ℝ]Z := nativeHoferBoundaryStandardJ
  have hK : ‖K‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖nativeHoferTargetConjugation w‖≤1*‖w‖
    rw [native_hofer_target_conjugation_norm_apply,one_mul]
  have hN : ‖N‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖(w.2,(0:P))‖≤1*‖w‖
    rw [one_mul,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact norm_snd_le _
  have he : nativeHoferShearedCoefficient t-S=t • K-t^2 • N := by
    change S+t • K-t^2 • N-S=t • K-t^2 • N
    abel
  change ‖nativeHoferShearedCoefficient t-S‖≤_
  rw [he]
  calc
    _≤‖t • K‖+‖(t^2) • N‖ := norm_sub_le _ _
    _=|t| * ‖K‖+t^2*‖N‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    _≤|t| * 1+t^2*1 := add_le_add (mul_le_mul_of_nonneg_left hK (abs_nonneg t))
      (mul_le_mul_of_nonneg_left hN (sq_nonneg t))
    _=_ := by rw [mul_one,mul_one]

theorem native_hofer_sheared_coefficient_not_anti_of_nonzero (t : ℝ) (ht : t≠0) :
    ¬nativeHoferBoundaryAnticommutes (nativeHoferShearedCoefficient t) := by
  intro h
  let x : Z := (domainS,0)
  have hfix : nativeHoferTargetConjugation x=x := native_hofer_target_conjugation_fixed rfl
  have hh := h x
  rw [hfix] at hh
  have hh' := congrArg (fun w : Z=>w.1.1) hh
  change (nativeHoferShearedCoefficient t x).1.1= -(nativeHoferShearedCoefficient t x).1.1 at hh'
  rw [native_hofer_sheared_coefficient_coordinates] at hh'
  simp [x,domainS] at hh'
  exact ht (by linarith)

/-- Failure of continuity and a nonzero jump on the same symmetric
open patch, even with an exact standard center and arbitrarily
small coefficients measured in the original product operator norm. -/
theorem actual_native_hofer_centered_arbitrarily_small_coefficient_can_jump
    {ε : ℝ} (hε : 0<ε) :
    let U := ball (0:P) 1
    let z : P := (0,1/2)
    ∃ B : P→(Z→L[ℝ]Z),Continuous B ∧ B 0=nativeHoferBoundaryStandardJ ∧
      (∀ w : P,∀ v : Z,B w (B w v)=-v) ∧
      (∀ w∈U,‖B w-nativeHoferBoundaryStandardJ‖<ε) ∧
      z∈U ∧ ¬nativeHoferBoundaryAnticommutes (B z) ∧
      nativeHoferReflectedCoefficient (B z)-B z≠0 ∧
      ¬ContinuousAt (nativeHoferVariableCoefficientExtension B) z := by
  let U := ball (0:P) 1
  let z : P := (0,1/2)
  let m := min (ε/4) (1/2)
  let B := fun w : P=>nativeHoferShearedCoefficient (m*w.2)
  have hm : 0<m := lt_min (by positivity) (by norm_num)
  have hm₁ : m≤1 := (min_le_right _ _).trans (by norm_num)
  have hmε : 2*m≤ε/2 := by
    have H : m≤ε/4 := min_le_left _ _
    linarith
  have hBc : Continuous B := native_hofer_sheared_coefficient_continuous.comp (continuous_const.mul continuous_snd)
  have hAt0 : B 0=nativeHoferBoundaryStandardJ := by simp [B,nativeHoferShearedCoefficient]
  have hSq (w : P) (v : Z) : B w (B w v)=-v := native_hofer_sheared_coefficient_square _ _
  have hSmall (w : P) (hw : w∈U) : ‖B w-nativeHoferBoundaryStandardJ‖<ε := by
    have hW : |w.2|≤1 := ((norm_snd_le w).trans (mem_ball_zero_iff.mp hw).le)
    have ht : |m*w.2|≤m := by
      rw [abs_mul,abs_of_nonneg hm.le]
      exact (mul_le_mul_of_nonneg_left hW hm.le).trans_eq (mul_one _)
    have ht₂ : (m*w.2)^2≤m^2 := by
      nlinarith only [sq_abs (m*w.2),
        mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hm.le (abs_nonneg (m*w.2)))]
    have hm₂ : m^2≤m := by nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hm₁)]
    have hh := native_hofer_sheared_coefficient_norm_diff_le (m*w.2)
    exact (hh.trans (by linarith : |m*w.2|+(m*w.2)^2≤ε/2)).trans_lt (half_lt_self hε)
  have hz : z∈U := mem_ball_zero_iff.mpr (by norm_num [z,Prod.norm_mk,Real.norm_eq_abs])
  have hAnti : ¬nativeHoferBoundaryAnticommutes (B z) :=
    native_hofer_sheared_coefficient_not_anti_of_nonzero _ (mul_ne_zero hm.ne' (by norm_num [z]))
  have hmU : MapsTo nativeHoferSourceMirror U U := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have h : ‖nativeHoferSourceMirror w‖=‖w‖ := by
      rw [native_hofer_source_mirror_apply,Prod.norm_mk,Prod.norm_mk,norm_neg]
    exact h.trans_lt (mem_ball_zero_iff.mp hw)
  have hJump := actual_native_hofer_variable_coefficient_jump B isOpen_ball hmU hBc.continuousOn hz rfl hAnti
  exact ⟨B,hBc,hAt0,hSq,hSmall,hz,hAnti,hJump⟩

#print axioms native_hofer_sheared_coefficient_square
#print axioms native_hofer_sheared_coefficient_norm_diff_le
#print axioms native_hofer_sheared_coefficient_not_anti_of_nonzero
#print axioms actual_native_hofer_centered_arbitrarily_small_coefficient_can_jump
end CannasHarness.Smooth.Ch11HoferNativeBoundary
