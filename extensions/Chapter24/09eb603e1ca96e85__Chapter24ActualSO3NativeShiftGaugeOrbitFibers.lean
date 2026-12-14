import CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
Exact original orbit fibers of the actual radius and radial covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitFibers

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection

variable {x : Position}

/-- The original positive frame carries each standard Euclidean direction
to its corresponding physical unit gauge vector. -/
theorem actualShiftGaugeFrame_apply_basis (hx : x ≠ 0) (z : ActualShiftedZero x) (j : Fin 3) :
    rotationCLM (actualShiftGaugeFrame hx z) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      (![actualShiftGaugeU z,actualShiftGaugeV z,actualShiftGaugeN z] : Fin 3 → Position) j := by
  rw [rotation_coordinates,EuclideanSpace.basisFun_apply,PiLp.ofLp_single,Matrix.mulVec_single_one]
  ext i
  exact actualShiftGaugeFrame_columns hx z i j

private theorem gauge_rotation_comp (g h : G) (u : Position) :
    rotationCLM (g*h) u = rotationCLM g (rotationCLM h u) := by
  rw [rotation_coordinates,rotation_coordinates,rotation_coordinates]
  change WithLp.toLp 2 ((g.val*h.val) *ᵥ u.ofLp) =
    WithLp.toLp 2 (g.val *ᵥ (h.val *ᵥ u.ofLp))
  rw [Matrix.mulVec_mulVec]

/-- The actual rotation between two original gauge frames, not merely
an abstract witness from a dimension count. -/
def actualShiftGaugeBetween (hx : x ≠ 0) (z w : ActualShiftedZero x) : G :=
  actualShiftGaugeFrame hx w * (actualShiftGaugeFrame hx z)⁻¹

theorem actualShiftGaugeBetween_columns (hx : x ≠ 0) (z w : ActualShiftedZero x) (j : Fin 3) :
    rotationCLM (actualShiftGaugeBetween hx z w)
      ((![actualShiftGaugeU z,actualShiftGaugeV z,actualShiftGaugeN z] : Fin 3 → Position) j) =
      (![actualShiftGaugeU w,actualShiftGaugeV w,actualShiftGaugeN w] : Fin 3 → Position) j := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ j
  have hz := actualShiftGaugeFrame_apply_basis hx z j
  have hw := actualShiftGaugeFrame_apply_basis hx w j
  rw [← hz,← hw,actualShiftGaugeBetween,gauge_rotation_comp]
  change rotationCLM (actualShiftGaugeFrame hx w)
      (rotationCLM (actualShiftGaugeFrame hx z)⁻¹ (rotationCLM (actualShiftGaugeFrame hx z) e)) =
    rotationCLM (actualShiftGaugeFrame hx w) e
  exact congrArg (rotationCLM (actualShiftGaugeFrame hx w))
    ((rotationDiffeomorph (actualShiftGaugeFrame hx z)).left_inv e)

/-- Equal physical radius and radial covector are sufficient: the
displayed rotation between their native frames sends one genuine original
zero to the other, including the true coadjoint factor. -/
theorem actualShiftGaugeBetween_smul_eq (hx : x ≠ 0) (z w : ActualShiftedZero x)
    (hr : actualShiftGaugeRadius z = actualShiftGaugeRadius w)
    (hs : actualShiftGaugeRadialCovector z = actualShiftGaugeRadialCovector w) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeBetween hx z w • z = w := by
  letI := actualShiftedZeroMulAction x
  let g := actualShiftGaugeBetween hx z w
  have hU : rotationCLM g (actualShiftGaugeU z) = actualShiftGaugeU w :=
    actualShiftGaugeBetween_columns hx z w 0
  have hV : rotationCLM g (actualShiftGaugeV z) = actualShiftGaugeV w :=
    actualShiftGaugeBetween_columns hx z w 1
  have hN : rotationCLM g (actualShiftGaugeN z) = actualShiftGaugeN w :=
    actualShiftGaugeBetween_columns hx z w 2
  have hq : rotationCLM g z.val.1.proj = w.val.1.proj := by
    rw [actualShiftGauge_position_radial hx z,actualShiftGauge_position_radial hx w,
      map_smul,hU,hr]
  have hy : rotationCLM g (rieszVector z.val.1.snd) = rieszVector w.val.1.snd := by
    rw [actualShiftGauge_covector_reconstruct hx z,actualShiftGauge_covector_reconstruct hx w,
      map_add,map_smul,map_smul,hU,hV,hr,hs]
  have ha : rotationCLM g z.val.2.val = w.val.2.val := by
    rw [actualShiftGauge_angle_radial hx z,actualShiftGauge_angle_radial hx w,map_smul,hN]
  apply Subtype.ext
  change actualNativeShiftAction g z.val = w.val
  apply Prod.ext
  · let P := phaseRieszUnpack z.val.1
    let Q := phaseRieszUnpack w.val.1
    have hp : phaseRieszPack P = z.val.1 := phaseRieszEquiv.apply_symm_apply _
    have hq' : phaseRieszPack Q = w.val.1 := phaseRieszEquiv.apply_symm_apply _
    change nativeCotangentRotation g z.val.1 = w.val.1
    calc
      _ = nativeCotangentRotation g (phaseRieszPack P) := congrArg (nativeCotangentRotation g) hp.symm
      _ = phaseRieszPack (rotationCLM g P.1,rotationCLM g P.2) :=
        nativeCotangentRotation_Riesz_square g P
      _ = phaseRieszPack Q := congrArg phaseRieszPack (Prod.ext hq hy)
      _ = _ := hq'
  · apply Subtype.ext
    change (actualOrbitRotation x g z.val.2).val = w.val.2.val
    exact (actualOrbitRotation_apply x g z.val.2).trans ha

theorem actualShiftGauge_sameOrbit_iff (hx : x ≠ 0) (z w : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    (∃ g : G, g • z = w) ↔
      actualShiftGaugeRadius z = actualShiftGaugeRadius w ∧
      actualShiftGaugeRadialCovector z = actualShiftGaugeRadialCovector w := by
  letI := actualShiftedZeroMulAction x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨(actualShiftGaugeRadius_invariant g z).symm,
      (actualShiftGaugeRadialCovector_invariant g z).symm⟩
  · rintro ⟨hr,hs⟩
    exact ⟨actualShiftGaugeBetween hx z w,actualShiftGaugeBetween_smul_eq hx z w hr hs⟩

/-- The fixed representative at every genuine coordinate pair lies in the
original orbit, with a literal specific rotation, not just an orbit class. -/
theorem actualShiftGaugeSection_actualOrbit (hx : x ≠ 0) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    let s := actualShiftGaugeSection hx ⟨actualShiftGaugeRadius z,actualShiftGaugeRadius_pos hx z⟩
      (actualShiftGaugeRadialCovector z)
    (actualShiftGaugeFrame hx z * (actualShiftGaugeFixedFrame hx)⁻¹) • s = z := by
  letI := actualShiftedZeroMulAction x
  let r : GaugeRadialBase := ⟨actualShiftGaugeRadius z,actualShiftGaugeRadius_pos hx z⟩
  let p := actualShiftGaugeRadialCovector z
  let s := actualShiftGaugeSection hx r p
  have h := actualShiftGaugeBetween_smul_eq hx s z
    (actualShiftGaugeSection_radius hx r p) (actualShiftGaugeSection_radialCovector hx r p)
  change (actualShiftGaugeFrame hx z * (actualShiftGaugeFixedFrame hx)⁻¹) • s = z
  rw [← actualShiftGaugeSection_fixedFrame hx r p]
  exact h

#print axioms actualShiftGaugeFrame_apply_basis
#print axioms actualShiftGaugeBetween_columns
#print axioms actualShiftGaugeBetween_smul_eq
#print axioms actualShiftGauge_sameOrbit_iff
#print axioms actualShiftGaugeSection_actualOrbit

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitFibers
