import CannasHarness.Chapter17ActualHopfDilationPolar
import CannasHarness.Chapter11OriginalHopfS3RadialTangents
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-! Actual realification of the author's complex two-space and its literal
unit sphere. The `S³` is exactly the accepted real Euclidean one from §11.
The punctured ambient norm is shown smooth by exp/log of its square. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 50000

noncomputable section
open scoped ContDiff BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11OriginalHopfPositive (Ambient ActualUnitSphere actualSquaredRadius
  actual_radius_squared_is_real_euclidean actual_unit_sphere_norm)

private def hopfComplexProj (i : Fin 2) : HopfComplexTwo →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ

def hopfSplitComplex : HopfComplexTwo →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi ![
      Complex.reCLM.comp (hopfComplexProj 0),
      Complex.imCLM.comp (hopfComplexProj 0),
      Complex.reCLM.comp (hopfComplexProj 1),
      Complex.imCLM.comp (hopfComplexProj 1)]

private def hopfCombinePair (i j : Fin 4) : Ambient →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp <|
    (EuclideanSpace.proj i).prod (EuclideanSpace.proj j)

def hopfCombineComplex : Ambient →L[ℝ] HopfComplexTwo :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi ![hopfCombinePair 0 1,hopfCombinePair 2 3]

@[simp] theorem hopfSplitComplex_zero (z : HopfComplexTwo) :
    hopfSplitComplex z (0 : Fin 4) = (z 0).re := rfl

@[simp] theorem hopfSplitComplex_one (z : HopfComplexTwo) :
    hopfSplitComplex z (1 : Fin 4) = (z 0).im := rfl

@[simp] theorem hopfSplitComplex_two (z : HopfComplexTwo) :
    hopfSplitComplex z (2 : Fin 4) = (z 1).re := rfl

@[simp] theorem hopfSplitComplex_three (z : HopfComplexTwo) :
    hopfSplitComplex z (3 : Fin 4) = (z 1).im := rfl

@[simp] theorem hopfCombineComplex_zero (p : Ambient) :
    hopfCombineComplex p (0 : Fin 2) = ⟨p 0,p 1⟩ := rfl

@[simp] theorem hopfCombineComplex_one (p : Ambient) :
    hopfCombineComplex p (1 : Fin 2) = ⟨p 2,p 3⟩ := rfl

@[simp] theorem hopfCombine_split (z : HopfComplexTwo) :
    hopfCombineComplex (hopfSplitComplex z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> exact Complex.eta _

@[simp] theorem hopfSplit_combine (p : Ambient) :
    hopfSplitComplex (hopfCombineComplex p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def hopfComplexTwoRealLinearEquiv : HopfComplexTwo ≃L[ℝ] Ambient where
  toLinearEquiv :=
    LinearEquiv.ofLinear hopfSplitComplex.toLinearMap hopfCombineComplex.toLinearMap
      (LinearMap.ext hopfSplit_combine) (LinearMap.ext hopfCombine_split)
  continuous_toFun := hopfSplitComplex.continuous
  continuous_invFun := hopfCombineComplex.continuous

theorem hopfSplitComplex_norm (z : HopfComplexTwo) : ‖hopfSplitComplex z‖ = ‖z‖ := by
  have hs : ‖hopfSplitComplex z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) z]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (hopfSplitComplex z 0)^2 + ((hopfSplitComplex z 1)^2 +
      ((hopfSplitComplex z 2)^2 + (hopfSplitComplex z 3)^2)) = ‖z 0‖^2 + ‖z 1‖^2
    simp only [hopfSplitComplex_zero,hopfSplitComplex_one,hopfSplitComplex_two,
      hopfSplitComplex_three,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem hopfCombineComplex_norm (p : Ambient) : ‖hopfCombineComplex p‖ = ‖p‖ := by
  rw [← hopfSplitComplex_norm (hopfCombineComplex p),hopfSplit_combine]

private theorem hopfSplitComplex_mem (z : HopfUnitSphere) :
    hopfSplitComplex z.1 ∈ Metric.sphere (0 : Ambient) 1 := by
  change dist (hopfSplitComplex z.1) 0 = 1
  rw [dist_zero_right,hopfSplitComplex_norm,hopfUnitSphere_norm]

private theorem hopfCombineComplex_mem (p : ActualUnitSphere) :
    hopfCombineComplex p.1 ∈ HopfUnitSphere := by
  change dist (hopfCombineComplex p.1) 0 = 1
  rw [dist_zero_right,hopfCombineComplex_norm,actual_unit_sphere_norm]

/-- The actual polar sphere in ℂ², with its inherited topology, is the
already formalized real S³ via actual componentwise realification. -/
def hopfUnitSphereRealHomeomorph : HopfUnitSphere ≃ₜ ActualUnitSphere where
  toFun z := ⟨hopfSplitComplex z.1,hopfSplitComplex_mem z⟩
  invFun p := ⟨hopfCombineComplex p.1,hopfCombineComplex_mem p⟩
  left_inv z := Subtype.ext (hopfCombine_split z.1)
  right_inv p := Subtype.ext (hopfSplit_combine p.1)
  continuous_toFun :=
    (hopfSplitComplex.continuous.comp continuous_subtype_val).subtype_mk hopfSplitComplex_mem
  continuous_invFun :=
    (hopfCombineComplex.continuous.comp continuous_subtype_val).subtype_mk hopfCombineComplex_mem

def hopfAmbientSq (z : HopfComplexTwo) : ℝ := actualSquaredRadius (hopfSplitComplex z)

theorem hopfAmbientSq_eq (z : HopfComplexTwo) : hopfAmbientSq z = ‖z‖ ^ 2 := by
  rw [hopfAmbientSq,actual_radius_squared_is_real_euclidean,hopfSplitComplex_norm]

theorem hopfAmbientSq_contDiff : ContDiff ℝ ∞ hopfAmbientSq := by
  unfold hopfAmbientSq actualSquaredRadius
  apply ContDiff.sum
  intro i _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hopfSplitComplex.contDiff).pow 2

theorem hopfComplexNorm_contDiffAt {z : HopfComplexTwo} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : HopfComplexTwo => ‖w‖) z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : hopfAmbientSq z ≠ 0 := by rw [hopfAmbientSq_eq]; exact pow_ne_zero 2 hzpos.ne'
  have hf : ContDiffAt ℝ ∞ (fun w => Real.exp (Real.log (hopfAmbientSq w) / 2)) z :=
    ((hopfAmbientSq_contDiff.contDiffAt.log hn).div_const 2).exp
  apply hf.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0}ᶜ : Set HopfComplexTwo) from hz)] with w hw
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [hopfAmbientSq_eq, Real.log_pow]
  simp only [Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),Real.exp_log hp]

theorem hopfLogRadiusAmbient_contDiffAt {z : HopfComplexTwo} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : HopfComplexTwo => Real.log ‖w‖ / Real.log 2) z :=
  ((hopfComplexNorm_contDiffAt hz).log (norm_ne_zero_iff.mpr hz)).div_const _

theorem hopfNormalizedRealAmbient_contDiffAt {z : HopfComplexTwo} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : HopfComplexTwo => ‖w‖⁻¹ • hopfSplitComplex w) z :=
  ((hopfComplexNorm_contDiffAt hz).inv (norm_ne_zero_iff.mpr hz)).smul
    hopfSplitComplex.contDiff.contDiffAt

theorem hopfUnitSphereRealHomeomorph_direction (z : HopfPuncture) :
    (hopfUnitSphereRealHomeomorph (hopfUnitDirection z) : Ambient) =
      ‖z.1‖⁻¹ • hopfSplitComplex z.1 := by
  change hopfSplitComplex (((‖z.1‖⁻¹ : ℝ) : ℂ) • z.1) = _
  rw [Complex.coe_smul]
  exact map_smul hopfSplitComplex _ _

#print axioms hopfComplexTwoRealLinearEquiv
#print axioms hopfSplitComplex_norm
#print axioms hopfUnitSphereRealHomeomorph
#print axioms hopfComplexNorm_contDiffAt
#print axioms hopfLogRadiusAmbient_contDiffAt
#print axioms hopfNormalizedRealAmbient_contDiffAt
#print axioms hopfUnitSphereRealHomeomorph_direction

end CannasHarness.Ch17ActualHopf

