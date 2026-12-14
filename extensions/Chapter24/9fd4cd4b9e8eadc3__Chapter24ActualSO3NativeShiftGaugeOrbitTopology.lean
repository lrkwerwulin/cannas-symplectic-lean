import CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitFibers

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual topological SO(3) orbit quotient in physical coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitFibers

variable {x : Position}

abbrev ActualShiftRadialPair := GaugeRadialBase × ℝ

/-- The literal two physical quotient coordinates on the actual zero. -/
def actualShiftGaugeCoordinates (hx : x ≠ 0) (z : ActualShiftedZero x) : ActualShiftRadialPair :=
  (⟨actualShiftGaugeRadius z,actualShiftGaugeRadius_pos hx z⟩,actualShiftGaugeRadialCovector z)

/-- Original orbit relation of the genuine restricted diagonal action. -/
def actualShiftGaugeOrbitRel (x : Position) : Setoid (ActualShiftedZero x) :=
  letI := actualShiftedZeroMulAction x
  MulAction.orbitRel G (ActualShiftedZero x)

abbrev ActualShiftGaugeOrbitQuotient (x : Position) := Quotient (actualShiftGaugeOrbitRel x)

theorem actualShiftGaugeOrbitRel_iff_coordinates (hx : x ≠ 0) (z w : ActualShiftedZero x) :
    actualShiftGaugeOrbitRel x z w ↔ actualShiftGaugeCoordinates hx z = actualShiftGaugeCoordinates hx w := by
  letI := actualShiftedZeroMulAction x
  change (∃ g : G, g • w = z) ↔ _
  rw [actualShiftGauge_sameOrbit_iff hx w z]
  constructor
  · rintro ⟨hr,hs⟩
    exact Prod.ext (Subtype.ext hr.symm) hs.symm
  · intro h
    exact ⟨(congrArg (fun b : ActualShiftRadialPair => b.1.val) h).symm,
      (congrArg (fun b : ActualShiftRadialPair => b.2) h).symm⟩

theorem actualShiftGaugeCoordinates_continuous (hx : x ≠ 0) :
    Continuous (actualShiftGaugeCoordinates hx) := by
  have ht : Continuous (fun z : ActualShiftedZero x => cotCoords z.val.1) :=
    cotCoords_smooth.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hr : Continuous (actualShiftGaugeRadius : ActualShiftedZero x → ℝ) := ht.fst.norm
  have hp : Continuous (actualShiftGaugeU : ActualShiftedZero x → Position) :=
    (hr.inv₀ fun z => (actualShiftGaugeRadius_pos hx z).ne').smul ht.fst
  have hs : Continuous (actualShiftGaugeRadialCovector : ActualShiftedZero x → ℝ) :=
    ht.snd.clm_apply hp
  exact (hr.subtype_mk _).prodMk hs

private theorem nativeRieszPacking_continuous : Continuous phaseRieszPack := by
  have h : Continuous (fun p : Phase => (p.1,rieszCovector p.2)) :=
    continuous_fst.prodMk ((innerSL ℝ : Position →L[ℝ] Cov).continuous.comp continuous_snd)
  exact cotPack_smooth.continuous.comp h

/-- The same original fixed-frame representative is a continuous lift
of every genuine radius/covector pair, in the original subtype topology. -/
theorem actualShiftGaugeSection_continuous (hx : x ≠ 0) :
    Continuous (fun t : ActualShiftRadialPair => actualShiftGaugeSection hx t.1 t.2) := by
  have hr : Continuous (fun t : ActualShiftRadialPair => t.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hQ : Continuous (fun t : ActualShiftRadialPair => t.1.val • actualShiftGaugeFixedU hx) :=
    hr.smul continuous_const
  have hY : Continuous (fun t : ActualShiftRadialPair =>
      t.2 • actualShiftGaugeFixedU hx + (‖x‖ / t.1.val) • actualShiftGaugeFixedV hx) :=
    (continuous_snd.smul continuous_const).add
      ((continuous_const.div hr (fun t => t.1.property.ne')).smul continuous_const)
  have h : Continuous (fun t : ActualShiftRadialPair => actualShiftGaugeSectionAmbient hx t.1 t.2) :=
    (nativeRieszPacking_continuous.comp (hQ.prodMk hY)).prodMk continuous_const
  exact h.subtype_mk _

theorem actualShiftGaugeCoordinates_section (hx : x ≠ 0) (r : ActualShiftRadialPair) :
    actualShiftGaugeCoordinates hx (actualShiftGaugeSection hx r.1 r.2) = r :=
  Prod.ext (Subtype.ext (actualShiftGaugeSection_radius hx r.1 r.2))
    (actualShiftGaugeSection_radialCovector hx r.1 r.2)

private theorem coordinates_respects_orbits (hx : x ≠ 0) :
    ∀ z w : ActualShiftedZero x, actualShiftGaugeOrbitRel x z w →
      actualShiftGaugeCoordinates hx z = actualShiftGaugeCoordinates hx w :=
  fun z w h => (actualShiftGaugeOrbitRel_iff_coordinates hx z w).mp h

/-- The native quotient topology itself is identified with the product
(0,∞) × ℝ. The inverse sends a pair to the class of the exact original
fixed-frame zero representative. No quotient manifold is installed. -/
def actualShiftGaugeOrbitHomeomorph (hx : x ≠ 0) :
    ActualShiftGaugeOrbitQuotient x ≃ₜ ActualShiftRadialPair where
  toFun := Quotient.lift (actualShiftGaugeCoordinates hx) (coordinates_respects_orbits hx)
  invFun := fun r => Quotient.mk'' (actualShiftGaugeSection hx r.1 r.2)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun z => ?_
    apply Quotient.sound
    apply (actualShiftGaugeOrbitRel_iff_coordinates hx _ _).mpr
    exact actualShiftGaugeCoordinates_section hx _
  right_inv := actualShiftGaugeCoordinates_section hx
  continuous_toFun := (actualShiftGaugeCoordinates_continuous hx).quotient_lift (coordinates_respects_orbits hx)
  continuous_invFun := continuous_quotient_mk'.comp (actualShiftGaugeSection_continuous hx)

theorem actualShiftGaugeOrbitHomeomorph_mk (hx : x ≠ 0) (z : ActualShiftedZero x) :
    actualShiftGaugeOrbitHomeomorph hx (Quotient.mk'' z) = actualShiftGaugeCoordinates hx z :=
  rfl

theorem actualShiftGaugeOrbitHomeomorph_symm_apply (hx : x ≠ 0) (r : ActualShiftRadialPair) :
    (actualShiftGaugeOrbitHomeomorph hx).symm r = Quotient.mk'' (actualShiftGaugeSection hx r.1 r.2) :=
  rfl

#print axioms actualShiftGaugeOrbitRel_iff_coordinates
#print axioms actualShiftGaugeCoordinates_continuous
#print axioms actualShiftGaugeSection_continuous
#print axioms actualShiftGaugeCoordinates_section
#print axioms actualShiftGaugeOrbitHomeomorph
#print axioms actualShiftGaugeOrbitHomeomorph_mk
#print axioms actualShiftGaugeOrbitHomeomorph_symm_apply

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
