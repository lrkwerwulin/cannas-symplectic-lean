import CannasHarness.Chapter25ActualHopfNativeCapPhase
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The inverse of the same original Hopf cap homeomorphism is smooth:
multiply the existing positive-pivot section by the actual unit phase
and corestrict to the same original stereographic S³ and open cap.
Both actual products are C∞ diffeomorphisms, without a new global
principal-bundle or radian-action structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open Function
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IW" => 𝓘(ℝ,ComplexPair)
local notation "IPT" => ModelWithCorners.prod IP IT
local notation "IBP" => ModelWithCorners.prod IB IP

/-- Genuine scaling on the actual original total sphere, in its native
atlas. This does not identify an independently charted radian group. -/
theorem actualHopfUnitPhaseScale_contMDiff :
    ContMDiff IPT IT ∞ (fun q : UnitPhase × HopfS3 => unitPhaseScale q.1 q.2) := by
  let f := fun q : UnitPhase × HopfS3 => unitPhaseScale q.1 q.2
  have hU : ContMDiff IPT IB ∞ (fun q : UnitPhase × HopfS3 => q.1.val) :=
    hopfUnitPhase_val_contMDiff.comp contMDiff_fst
  have hV : ContMDiff IPT IW ∞ (fun q : UnitPhase × HopfS3 => q.2.val) :=
    actualHopfS3_val_contMDiff.comp contMDiff_snd
  have hF : ContMDiff IPT IW ∞ (fun q => (f q).val) := by
    apply contMDiff_pi_space.mpr
    intro j
    have hP : ContMDiff IPT IB ∞ (fun q : UnitPhase × HopfS3 => q.2.val j) :=
      (ContinuousLinearMap.proj j : ComplexPair →L[ℝ] ℂ).contMDiff.comp hV
    have hm : ContDiff ℝ ∞ (fun a : ℂ × ℂ => a.1 * a.2) :=
      contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp (hU.prodMk_space hP)
  have hC : Continuous f := hF.continuous.subtype_mk (fun q => (f q).property)
  intro q
  exact hopfS3_contMDiffAt_of_val q hC.continuousAt hF.contMDiffAt

/-- Literal inverse of the original homeomorphism. In particular it is
not a distinct product map after an unidentified change of coordinates. -/
theorem actualCapTrivialization_inverse_contMDiff (i : Fin 2) :
    ContMDiff (M := ↥(hopfCapOpen i) × UnitPhase) (M' := ↥(hopfCapTotalOpen i))
      IBP IT ∞ (fun q => (actualCapTrivialization i).symm q) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapTotalOpen i)]
  have hp : ContMDiff IBP IPT ∞
      (fun q : ↥(hopfCapOpen i) × UnitPhase => (q.2, actualCapSection i q.1)) :=
    contMDiff_snd.prodMk ((actualCapSection_contMDiff i).comp contMDiff_fst)
  exact actualHopfUnitPhaseScale_contMDiff.comp hp

def actualCapDiffeomorph (i : Fin 2) :
    Diffeomorph IT IBP (↥(hopfCapTotalOpen i)) (↥(hopfCapOpen i) × UnitPhase) ∞ where
  toEquiv := (actualCapTrivialization i).toEquiv
  contMDiff_toFun := actualCapTrivialization_forward_contMDiff i
  contMDiff_invFun := actualCapTrivialization_inverse_contMDiff i

/-- The new C∞ datum leaves every underlying point and both directions
of the already accepted original homeomorphism untouched. -/
theorem actualCapDiffeomorph_toHomeomorph (i : Fin 2) :
    (actualCapDiffeomorph i).toHomeomorph = actualCapTrivialization i := by
  ext q <;> rfl

theorem actualCapDiffeomorph_over_base (i : Fin 2) (z : hopfCapTotalOpen i) :
    (actualCapDiffeomorph i z).1.val = actualHopfRound z.val := rfl

theorem actualCapDiffeomorph_inverse_coordinate (i : Fin 2) (b : hopfCapOpen i)
    (u : UnitPhase) (j : Fin 2) :
    ((actualCapDiffeomorph i).symm (b,u)).val.val j =
      u.val * (actualCapSection i b).val j := rfl

#print axioms actualHopfUnitPhaseScale_contMDiff
#print axioms actualCapTrivialization_inverse_contMDiff
#print axioms actualCapDiffeomorph
#print axioms actualCapDiffeomorph_toHomeomorph
#print axioms actualCapDiffeomorph_over_base
#print axioms actualCapDiffeomorph_inverse_coordinate
end CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
