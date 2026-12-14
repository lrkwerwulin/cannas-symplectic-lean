import CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
import CannasHarness.Chapter23ActualAddCircleAtlas

/-! The actual original RadianGroup action is jointly smooth for its
genuine p = 2π real quotient clocks and the actual native Hopf sphere.
The very same two cap diffeomorphisms intertwine the actual action
with the same scalar multiplication of unit phases. No new global
bundled principal structure or independent LieGroup claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeRadianAction
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup circlePhase circlePhase_cast)
open CannasHarness.Chapter24WeightedNegativeLevelSlice (norm_circlePhase)
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter29LiteralBookSphereNativePhase (bookNativeUnitPhaseChartedSpace)
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace bookNativeUnitPhaseChartedSpace
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IRT" => ModelWithCorners.prod IR IT
local notation "IPT" => ModelWithCorners.prod IP IT
local notation "IBP" => ModelWithCorners.prod IB IP

/-- The actual old atlas at the literal period 2π. The underlying topology
is unchanged by the multiplicative tag on the original AddCircle. -/
@[implicit_reducible]
def actualHopfRadianGroupChartedSpace : ChartedSpace ℝ RadianGroup :=
  actualAddCircleChartedSpace (2 * Real.pi) Real.two_pi_pos

attribute [local instance] actualHopfRadianGroupChartedSpace

theorem actualHopfRadianGroup_isManifold : IsManifold IR ∞ RadianGroup :=
  actualAddCircle_isManifold (2 * Real.pi) Real.two_pi_pos

/-- The original scalar phase is smooth, not merely continuous:
the inverse of the actual preferred chart is the literal real quotient. -/
theorem actualHopfRadianGroup_scalar_contMDiff :
    ContMDiff IR IB ∞ (fun g : RadianGroup => circlePhase (Multiplicative.toAdd g)) := by
  intro g
  rw [contMDiffAt_iff_source]
  let a := Quotient.out (Multiplicative.toAdd g) - (2 * Real.pi) / 2
  have hread : (fun g : RadianGroup => circlePhase (Multiplicative.toAdd g)) ∘
      (extChartAt IR g).symm = fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := by
    funext t
    change circlePhase (actualCircleWindow (2 * Real.pi) Real.two_pi_pos a t) = _
    rw [actualCircleWindow_apply, circlePhase_cast]
  rw [hread]
  have h : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact (h.contMDiff _).contMDiffWithinAt

def actualHopfRadianUnitPhase (g : RadianGroup) : UnitPhase :=
  ⟨circlePhase (Multiplicative.toAdd g), norm_circlePhase (Multiplicative.toAdd g)⟩

theorem actualHopfRadianUnitPhase_on_real (t : ℝ) :
    (actualHopfRadianUnitPhase (Multiplicative.ofAdd (t : Radian))).val =
      Complex.exp ((t : ℂ) * Complex.I) :=
  circlePhase_cast t

theorem actualHopfRadianUnitPhase_contMDiff :
    ContMDiff IR IP ∞ actualHopfRadianUnitPhase := by
  let c := fun g : RadianGroup => circlePhase (Multiplicative.toAdd g)
  have hn (g : RadianGroup) : c g ≠ 0 := by
    apply norm_ne_zero_iff.mp
    change ‖circlePhase (Multiplicative.toAdd g)‖ ≠ 0
    rw [norm_circlePhase]
    exact one_ne_zero
  have he : actualHopfRadianUnitPhase = fun g => hopfUnitPhaseOfBook (bookUnitize (c g)) := by
    funext g
    apply Subtype.ext
    change c g = bookUnitizeValue (c g)
    rw [bookUnitizeValue_of_ne (hn g)]
    change circlePhase (Multiplicative.toAdd g) =
      circlePhase (Multiplicative.toAdd g) / (‖circlePhase (Multiplicative.toAdd g)‖ : ℂ)
    rw [norm_circlePhase, Complex.ofReal_one, div_one]
  rw [he]
  intro g
  have hp := (bookNativeUnitize_contMDiffAt (c g) (hn g)).comp g
    actualHopfRadianGroup_scalar_contMDiff.contMDiffAt
  exact hopfUnitPhaseOfBook_contMDiff.contMDiffAt.comp g hp

theorem actualHopfRotate_eq_phaseScale (g : RadianGroup) (z : HopfS3) :
    rotate g z = unitPhaseScale (actualHopfRadianUnitPhase g) z := by
  apply Subtype.ext
  funext i
  rw [rotate_coordinate]
  rfl

theorem actualHopfRotate_joint_contMDiff :
    ContMDiff IRT IT ∞ (fun q : RadianGroup × HopfS3 => rotate q.1 q.2) := by
  have he : (fun q : RadianGroup × HopfS3 => rotate q.1 q.2) =
      fun q : RadianGroup × HopfS3 => unitPhaseScale (actualHopfRadianUnitPhase q.1) q.2 :=
    funext fun q => actualHopfRotate_eq_phaseScale q.1 q.2
  rw [he]
  have hp : ContMDiff IRT IPT ∞
      (fun q : RadianGroup × HopfS3 => (actualHopfRadianUnitPhase q.1,q.2)) :=
    (actualHopfRadianUnitPhase_contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact actualHopfUnitPhaseScale_contMDiff.comp hp

/-- Restriction of that very same original map to an actual open
invariant cap total space, with its inherited native atlas. -/
theorem actualHopfRotateCap_joint_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapTotalOpen i)) IRT IT ∞
      (fun q : RadianGroup × ↥(hopfCapTotalOpen i) => rotateCap i q.1 q.2) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapTotalOpen i)]
  have hp : ContMDiff IRT IRT ∞
      (fun q : RadianGroup × ↥(hopfCapTotalOpen i) => (q.1,q.2.val)) :=
    contMDiff_fst.prodMk ((contMDiff_subtype_val (U := hopfCapTotalOpen i)).comp contMDiff_snd)
  exact actualHopfRotate_joint_contMDiff.comp hp

/-- Nothing about the old equivariance changed when the maps became
diffeomorphisms: the base is fixed and the genuine unit phase is multiplied. -/
theorem actualHopfCapDiffeomorph_equivariant (i : Fin 2) (g : RadianGroup)
    (z : hopfCapTotalOpen i) :
    (actualCapDiffeomorph i (rotateCap i g z)).1 = (actualCapDiffeomorph i z).1 ∧
      (actualCapDiffeomorph i (rotateCap i g z)).2.val =
        (actualHopfRadianUnitPhase g).val * (actualCapDiffeomorph i z).2.val :=
  actualCapTrivialization_action i g z

theorem actualHopfCapDiffeomorph_rotate_joint_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i) × UnitPhase) IRT IBP ∞
      (fun q : RadianGroup × ↥(hopfCapTotalOpen i) =>
        actualCapDiffeomorph i (rotateCap i q.1 q.2)) :=
  (actualCapDiffeomorph i).contMDiff_toFun.comp (actualHopfRotateCap_joint_contMDiff i)

#print axioms actualHopfRadianGroup_isManifold
#print axioms actualHopfRadianGroup_scalar_contMDiff
#print axioms actualHopfRadianUnitPhase_on_real
#print axioms actualHopfRadianUnitPhase_contMDiff
#print axioms actualHopfRotate_eq_phaseScale
#print axioms actualHopfRotate_joint_contMDiff
#print axioms actualHopfRotateCap_joint_contMDiff
#print axioms actualHopfCapDiffeomorph_equivariant
#print axioms actualHopfCapDiffeomorph_rotate_joint_contMDiff
end CannasHarness.Chapter25ActualHopfNativeRadianAction
