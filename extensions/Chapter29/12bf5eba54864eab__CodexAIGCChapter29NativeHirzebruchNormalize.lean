import CannasHarness.CodexAIGCChapter29NativeHirzebruchLevel
import CannasHarness.CodexAIGCChapter25NativeHopfSphereHomeomorph

/-! The actual two-circle level is equivariantly a product of the
literal unit complex three-spheres, with exact twisting weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

open Set Metric Topology
open scoped Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzUnitPair := {v : HirzPair // hirzEnergy v = 1}
abbrev HirzSpheres := ReebUnitSphere 1 × ReebUnitSphere 1

def hirzRadial (r : ℝ) (p : HirzPair) : HirzPair :=
  (r : ℂ) • p

theorem hirzRadial_continuous : Continuous (fun w : ℝ × HirzPair ↦ hirzRadial w.1 w.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

theorem hirzRadial_energy (r : ℝ) (p : HirzPair) :
    hirzEnergy (hirzRadial r p) = r^2 * hirzEnergy p := by
  simp only [hirzEnergy,hirzRadial,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal]
  ring

theorem hirzRadial_mul (r s : ℝ) (v : HirzPair) :
    hirzRadial r (hirzRadial s v) = hirzRadial (r*s) v := by
  unfold hirzRadial
  rw [Complex.ofReal_mul,smul_smul]

theorem hirzRadial_one (v : HirzPair) : hirzRadial 1 v = v := by simp [hirzRadial]

def hirzWidth (n : ℕ) (v : HirzUnitPair) : ℝ :=
  (n:ℝ)+1-(n:ℝ)*Complex.normSq (v.val 0)

theorem hirzWidth_pos (n : ℕ) (v : HirzUnitPair) : 0 < hirzWidth n v := by
  have hv := v.property
  unfold hirzEnergy at hv
  have hl : Complex.normSq (v.val 0) ≤ 1 := by
    linarith only [hv,Complex.normSq_nonneg (v.val 1)]
  have H : (n:ℝ)*Complex.normSq (v.val 0) ≤ (n:ℝ) :=
    mul_le_of_le_one_right (by positivity) hl
  unfold hirzWidth
  linarith only [H]

def hirzRadius (n : ℕ) (v : HirzUnitPair) : ℝ := Real.sqrt (hirzWidth n v)

theorem hirzRadius_pos (n : ℕ) (v : HirzUnitPair) : 0 < hirzRadius n v :=
  Real.sqrt_pos.2 (hirzWidth_pos n v)

theorem hirzRadius_sq (n : ℕ) (v : HirzUnitPair) :
    hirzRadius n v ^ 2 = hirzWidth n v := Real.sq_sqrt (hirzWidth_pos n v).le

theorem hirzRadius_continuous (n : ℕ) : Continuous (hirzRadius n) := by
  unfold hirzRadius hirzWidth
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub (continuous_const.mul
    (Complex.continuous_normSq.comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)))

def hirzFirstUnit (n : ℕ) (z : HirzLevel n) : HirzUnitPair :=
  ⟨z.val.1,hirzLevel_energy₁ n z⟩

theorem hirzSecond_energy (n : ℕ) (z : HirzLevel n) :
    hirzEnergy z.val.2 = hirzWidth n (hirzFirstUnit n z) := by
  have h := hirzLevel_energy₂ n z
  unfold hirzWidth hirzFirstUnit
  linarith only [h]

def hirzSecondUnit (n : ℕ) (z : HirzLevel n) : HirzUnitPair :=
  ⟨hirzRadial (hirzRadius n (hirzFirstUnit n z))⁻¹ z.val.2,by
    rw [hirzRadial_energy,hirzSecond_energy,← hirzRadius_sq,inv_pow,inv_mul_cancel₀]
    exact pow_ne_zero _ (hirzRadius_pos n (hirzFirstUnit n z)).ne'⟩

def hirzLevelFromUnit (n : ℕ) (z : HirzUnitPair × HirzUnitPair) : HirzLevel n :=
  ⟨(z.1.val,hirzRadial (hirzRadius n z.1) z.2.val),by
    apply Prod.ext
    · change hirzEnergy z.1.val-1 = 0
      rw [z.1.property,sub_self]
    · change hirzEnergy (hirzRadial (hirzRadius n z.1) z.2.val) +
        (n:ℝ)*Complex.normSq (z.1.val 0)-((n:ℝ)+1) = 0
      rw [hirzRadial_energy,z.2.property,mul_one,hirzRadius_sq,hirzWidth]
      ring⟩

def hirzLevelUnitHomeomorph (n : ℕ) : HirzLevel n ≃ₜ HirzUnitPair × HirzUnitPair where
  toFun z := (hirzFirstUnit n z,hirzSecondUnit n z)
  invFun := hirzLevelFromUnit n
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change hirzRadial (hirzRadius n (hirzFirstUnit n z))
        (hirzRadial (hirzRadius n (hirzFirstUnit n z))⁻¹ z.val.2) = z.val.2
      rw [hirzRadial_mul,mul_inv_cancel₀ (hirzRadius_pos n _).ne',hirzRadial_one]
  right_inv z := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change hirzRadial (hirzRadius n z.1)⁻¹ (hirzRadial (hirzRadius n z.1) z.2.val) =
        z.2.val
      rw [hirzRadial_mul,inv_mul_cancel₀ (hirzRadius_pos n _).ne',hirzRadial_one]
  continuous_toFun := by
    have h₁ : Continuous (hirzFirstUnit n) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hr := (hirzRadius_continuous n).comp h₁
    have hi := hr.inv₀ (fun z ↦ (hirzRadius_pos n (hirzFirstUnit n z)).ne')
    have h₂ : Continuous (hirzSecondUnit n) :=
      (hirzRadial_continuous.comp (hi.prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact h₁.prodMk h₂
  continuous_invFun := by
    have h₁ : Continuous (fun z : HirzUnitPair × HirzUnitPair ↦ z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun z : HirzUnitPair × HirzUnitPair ↦ z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (h₁.prodMk (hirzRadial_continuous.comp
      (((hirzRadius_continuous n).comp continuous_fst).prodMk h₂))).subtype_mk _

/-- The normalized coordinates are identified with the earlier
actual S³, not with a new topological copy only. -/
def hirzUnitSphereHomeomorph : HirzUnitPair ≃ₜ ReebUnitSphere 1 where
  toFun z := hopfUnitPairPoint (z.val 0) (z.val 1) z.property
  invFun p := ⟨complexCoordinates 1 p.val,hopfUnitNormSq p⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hopfUnitPairPoint_0 _ _ z.property
    · exact hopfUnitPairPoint_1 _ _ z.property
  right_inv p := by
    apply Subtype.ext
    apply complexCoordinates_injective 1
    funext i
    fin_cases i
    · exact hopfUnitPairPoint_0 _ _ (hopfUnitNormSq p)
    · exact hopfUnitPairPoint_1 _ _ (hopfUnitNormSq p)
  continuous_toFun := by
    have h₀ : Continuous (fun z : HirzUnitPair ↦ z.val 0) :=
      (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
    have h₁ : Continuous (fun z : HirzUnitPair ↦ z.val 1) :=
      (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
    have h : Continuous (fun z : HirzUnitPair ↦ (![z.val 0,z.val 1] : HirzPair)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact h₀
      · exact h₁
    exact ((realifyHopfCoordsCLM 1).continuous.comp h).subtype_mk _
  continuous_invFun := ((complexCoordinates_continuous 1).comp continuous_subtype_val).subtype_mk _

def hirzLevelSpheresHomeomorph (n : ℕ) : HirzLevel n ≃ₜ HirzSpheres :=
  (hirzLevelUnitHomeomorph n).trans (hirzUnitSphereHomeomorph.prodCongr hirzUnitSphereHomeomorph)

end CannasHarness.Delzant.Ch29Hirzebruch
