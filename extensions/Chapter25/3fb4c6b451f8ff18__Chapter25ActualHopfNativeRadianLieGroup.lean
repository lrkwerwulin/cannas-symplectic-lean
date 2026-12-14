import CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Native inversion of the literal radian structure group of the original
round Hopf fibration. Real complex conjugation in the actual unit phase
identifies with the genuine group inverse. The same previously checked
atlas and actual weighted level action give the smooth Lie group action. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter24WeightedActualProjectivization (circleLevelAction)
open CannasHarness.Chapter24WeightedDirectChartCompatibility (unitPhase)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfCapTrivializations (UnitPhase)
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookSphereNativePhase (bookNativeUnitPhaseChartedSpace)

attribute [local instance] actualHopfRadianGroupChartedSpace hopfUnitPhaseChartedSpace
  hopfS3ChartedSpace bookNativeUnitPhaseChartedSpace actualHopfRadianGroup_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)

/-- Conjugation on the very same norm-one unit phase, without any angle choice. -/
def actualHopfUnitPhaseConj (u : UnitPhase) : UnitPhase :=
  ⟨conj u.val, (Complex.norm_conj u.val).trans u.property⟩

theorem actualHopfUnitPhaseConj_contMDiff :
    ContMDiff IP IP ∞ actualHopfUnitPhaseConj := by
  let c : UnitPhase → ℂ := fun u => conj u.val
  have hC : ContMDiff IP IB ∞ c :=
    (show ContDiff ℝ ∞ (fun z : ℂ => conj z) from
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff).contMDiff.comp hopfUnitPhase_val_contMDiff
  have hc (u : UnitPhase) : ‖c u‖ = 1 := (Complex.norm_conj u.val).trans u.property
  have hn (u : UnitPhase) : c u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hc u]; exact one_ne_zero)
  have hF : ContMDiff IP IP ∞ (fun u => hopfUnitPhaseOfBook (bookUnitize (c u))) := by
    intro u
    have h₁ := (bookNativeUnitize_contMDiffAt (c u) (hn u)).comp u hC.contMDiffAt
    exact hopfUnitPhaseOfBook_contMDiff.contMDiffAt.comp u h₁
  have he : (fun u => hopfUnitPhaseOfBook (bookUnitize (c u))) = actualHopfUnitPhaseConj := by
    funext u
    apply Subtype.ext
    change bookUnitizeValue (c u) = c u
    rw [bookUnitizeValue_of_ne (hn u),hc u,Complex.ofReal_one,div_one]
  exact he ▸ hF

theorem actualHopfRadianPhaseDiffeomorph_inv (g : RadianGroup) :
    actualHopfRadianPhaseDiffeomorph g⁻¹ =
      actualHopfUnitPhaseConj (actualHopfRadianPhaseDiffeomorph g) := by
  apply Subtype.ext
  let u : UnitPhase := actualHopfRadianPhaseDiffeomorph g
  have hu : u.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [u.property]; exact one_ne_zero)
  have h₁ : u.val * (actualHopfRadianPhaseDiffeomorph g⁻¹).val = 1 := by
    change (actualHopfRadianPhaseDiffeomorph g).val *
      (actualHopfRadianPhaseDiffeomorph g⁻¹).val = 1
    have h : g*g⁻¹ = 1 := by simp
    rw [← actualHopfRadianPhaseDiffeomorph_mul,h]
    exact congrArg (fun q : ℂˣ => (q : ℂ)) (map_one unitPhase)
  have h₂ : u.val * conj u.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u.property,one_pow,Complex.ofReal_one]
  exact mul_left_cancel₀ hu (h₁.trans h₂.symm)

theorem actualHopfRadianGroup_inv_contMDiff :
    ContMDiff IR IR ∞ (fun g : RadianGroup => g⁻¹) := by
  have he : (fun g : RadianGroup => g⁻¹) =
      actualHopfRadianPhaseDiffeomorph.symm ∘ actualHopfUnitPhaseConj ∘
        actualHopfRadianPhaseDiffeomorph := by
    funext g
    apply actualHopfRadianPhaseDiffeomorph.injective
    change actualHopfRadianPhaseDiffeomorph g⁻¹ =
      actualHopfRadianPhaseDiffeomorph (actualHopfRadianPhaseDiffeomorph.symm
        (actualHopfUnitPhaseConj (actualHopfRadianPhaseDiffeomorph g)))
    rw [Diffeomorph.apply_symm_apply]
    exact actualHopfRadianPhaseDiffeomorph_inv g
  rw [he]
  exact actualHopfRadianPhase_inverse_contMDiff.comp
    (actualHopfUnitPhaseConj_contMDiff.comp actualHopfRadianUnitPhase_contMDiff)

/-- A named instance of the actual Lie group on the already selected
radian atlas. No new group structure is installed. -/
theorem actualHopfRadianGroup_lieGroup : LieGroup IR ∞ RadianGroup where
  contMDiff_mul := actualHopfRadianGroup_mul_contMDiff
  contMDiff_inv := actualHopfRadianGroup_inv_contMDiff

/-- Named copy of the very same level MulAction used to define original rotate. -/
@[implicit_reducible]
def actualHopfRadianMulAction : MulAction RadianGroup HopfS3 :=
  circleLevelAction unitWeights unitLevel

attribute [local instance] actualHopfRadianMulAction

theorem actualHopfRadianSmul_eq_rotate (g : RadianGroup) (z : HopfS3) :
    g • z = rotate g z := rfl

theorem actualHopfRadian_action_contMDiffSMul :
    ContMDiffSMul IR IT ∞ RadianGroup HopfS3 where
  contMDiff_smul := actualHopfRotate_joint_contMDiff

#print axioms actualHopfUnitPhaseConj_contMDiff
#print axioms actualHopfRadianPhaseDiffeomorph_inv
#print axioms actualHopfRadianGroup_inv_contMDiff
#print axioms actualHopfRadianGroup_lieGroup
#print axioms actualHopfRadianMulAction
#print axioms actualHopfRadianSmul_eq_rotate
#print axioms actualHopfRadian_action_contMDiffSMul
end CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
