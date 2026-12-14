import CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The literal original angular dual level, its genuine coadjoint stabilizer,
and its embedding into the same signed shifted zero level at the orbit base.
The stabilizer is not replaced by an independently selected circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3NativeKksMoment Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeOrbitTopology

/-- The original action on the actual continuous dual of the Gram tangent. -/
@[reducible] def actualSO3NativeCoadjointMulAction : MulAction G NativeSkewDual where
  smul := actualSO3Coadjoint
  one_smul := actualSO3Coadjoint_one
  mul_smul := actualSO3Coadjoint_mul

def actualSO3NativeFixedValue (x : Position) : NativeSkewDual :=
  actualDualAxialIdentification x

/-- The source is literally the preimage of the given native dual value
under the real cotangent angular moment. -/
abbrev ActualSO3NativeFixedLevel (x : Position) :=
  {q : NativeCotangent // actualSO3AngularDual q = actualSO3NativeFixedValue x}

/-- The group in the original fixed-level quotient is the actual
coadjoint stabilizer of that very dual value. -/
def actualSO3NativeValueStabilizer (x : Position) : Subgroup G :=
  letI := actualSO3NativeCoadjointMulAction
  MulAction.stabilizer G (actualSO3NativeFixedValue x)

theorem actualSO3NativeValueStabilizer_iff (x : Position) (g : G) :
    g ∈ actualSO3NativeValueStabilizer x ↔
      actualSO3Coadjoint g (actualDualAxialIdentification x) = actualDualAxialIdentification x :=
  Iff.rfl

theorem actualSO3NativeValueStabilizer_iff_axial (x : Position) (g : G) :
    g ∈ actualSO3NativeValueStabilizer x ↔ rotationCLM g x = x := by
  rw [actualSO3NativeValueStabilizer_iff,actualCoadjoint_is_original_rotation]
  exact actualDualAxialIdentification.injective.eq_iff

theorem actualSO3NativeValueStabilizer_iff_orbitBase (x : Position) (g : G) :
    letI := actualOrbitMulAction x
    g ∈ actualSO3NativeValueStabilizer x ↔ g • actualOrbitBase x = actualOrbitBase x := by
  letI := actualOrbitMulAction x
  rw [actualSO3NativeValueStabilizer_iff_axial]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

/-- The restricted action uses the same original native cotangent rotation. -/
@[reducible] def actualSO3NativeFixedLevelMulAction (x : Position) :
    MulAction (actualSO3NativeValueStabilizer x) (ActualSO3NativeFixedLevel x) where
  smul g q :=
    ⟨nativeCotangentRotation g.val q.val,
      (actualSO3AngularDual_equivariant g.val q.val).trans
        ((congrArg (actualSO3Coadjoint g.val) q.property).trans
          ((actualSO3NativeValueStabilizer_iff x g.val).mp g.property))⟩
  one_smul q := Subtype.ext (nativeCotangentRotation_one q.val)
  mul_smul g h q := Subtype.ext (nativeCotangentRotation_mul g.val h.val q.val)

/-- The forward representative comparison inserts the original orbit base,
and lies on the literal zero of μ−ι, not on a translated model. -/
def actualSO3NativeFixedLevelEmbed (x : Position) (q : ActualSO3NativeFixedLevel x) :
    ActualShiftedZero x :=
  ⟨(q.val,actualOrbitBase x),sub_eq_zero.mpr q.property⟩

theorem actualSO3NativeFixedLevelEmbed_value (x : Position) (q : ActualSO3NativeFixedLevel x) :
    (actualSO3NativeFixedLevelEmbed x q).val = (q.val,actualOrbitBase x) :=
  rfl

theorem actualSO3NativeFixedLevelEmbed_injective (x : Position) :
    Injective (actualSO3NativeFixedLevelEmbed x) := by
  intro q p h
  apply Subtype.ext
  exact congrArg (fun z : ActualShiftedZero x => z.val.1) h

theorem actualSO3NativeFixedLevelEmbed_continuous (x : Position) :
    Continuous (actualSO3NativeFixedLevelEmbed x) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem actualSO3NativeFixedLevelEmbed_equivariant (x : Position)
    (g : actualSO3NativeValueStabilizer x) (q : ActualSO3NativeFixedLevel x) :
    letI := actualSO3NativeFixedLevelMulAction x
    letI := actualShiftedZeroMulAction x
    actualSO3NativeFixedLevelEmbed x (g • q) = (g : G) • actualSO3NativeFixedLevelEmbed x q := by
  letI := actualSO3NativeFixedLevelMulAction x
  letI := actualShiftedZeroMulAction x
  letI := actualOrbitMulAction x
  apply Subtype.ext
  exact Prod.ext rfl (((actualSO3NativeValueStabilizer_iff_orbitBase x g.val).mp g.property).symm)

theorem actualSO3NativeFixedLevelEmbed_orbitRel_iff (x : Position)
    (q p : ActualSO3NativeFixedLevel x) :
    letI := actualSO3NativeFixedLevelMulAction x
    MulAction.orbitRel (actualSO3NativeValueStabilizer x) (ActualSO3NativeFixedLevel x) q p ↔
      actualShiftGaugeOrbitRel x (actualSO3NativeFixedLevelEmbed x q)
        (actualSO3NativeFixedLevelEmbed x p) := by
  letI := actualSO3NativeFixedLevelMulAction x
  letI := actualShiftedZeroMulAction x
  letI := actualOrbitMulAction x
  change (∃ g : actualSO3NativeValueStabilizer x, g • p = q) ↔
    (∃ g : G, g • actualSO3NativeFixedLevelEmbed x p = actualSO3NativeFixedLevelEmbed x q)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g.val,?_⟩
    rw [← actualSO3NativeFixedLevelEmbed_equivariant x g p,hg]
  · rintro ⟨g,hg⟩
    have hBase : g • actualOrbitBase x = actualOrbitBase x :=
      congrArg (fun z : ActualShiftedZero x => z.val.2) hg
    let a : actualSO3NativeValueStabilizer x :=
      ⟨g,(actualSO3NativeValueStabilizer_iff_orbitBase x g).mpr hBase⟩
    refine ⟨a,actualSO3NativeFixedLevelEmbed_injective x ?_⟩
    exact (actualSO3NativeFixedLevelEmbed_equivariant x a p).trans hg

/-- Recentring by any true orbit representative moves the coadjoint
component of the actual shifted-zero point back to the literal base. -/
theorem actualSO3NativeRecentered_orbitBase (x : Position) (z : ActualShiftedZero x) (g : G) :
    letI := actualOrbitMulAction x
    letI := actualShiftedZeroMulAction x
    g • actualOrbitBase x = z.val.2 → ((g⁻¹) • z).val.2 = actualOrbitBase x := by
  letI := actualOrbitMulAction x
  letI := actualShiftedZeroMulAction x
  intro h
  change (g⁻¹) • z.val.2 = actualOrbitBase x
  rw [← h,inv_smul_smul]

/-- Actual dual evaluation of the recentered original phase point. -/
theorem actualSO3NativeRecenteredPoint_moment (x : Position) (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    actualSO3AngularDual (nativeCotangentRotation g⁻¹ z.val.1) = actualSO3NativeFixedValue x := by
  have hz : actualSO3AngularDual z.val.1 = actualDualAxialIdentification z.val.2.val := by
    apply sub_eq_zero.mp
    exact z.property
  have hb : actualOrbitRotation x g⁻¹ z.val.2 = actualOrbitBase x := by
    change (actualOrbitRotation x g).symm z.val.2 = actualOrbitBase x
    rw [← hg,(actualOrbitRotation x g).symm_apply_apply]
  have hD := actualOrbitJointAction_dual g⁻¹ z.val.2
  change actualDualAxialIdentification (actualOrbitRotation x g⁻¹ z.val.2).val =
    actualSO3Coadjoint g⁻¹ (actualDualAxialIdentification z.val.2.val) at hD
  rw [hb] at hD
  exact (actualSO3AngularDual_equivariant g⁻¹ z.val.1).trans
    ((congrArg (actualSO3Coadjoint g⁻¹) hz).trans hD.symm)

/-- The actual recentered original phase point, verified to land on the
literal angular dual level rather than merely an unspecified orbit. -/
def actualSO3NativeRecenteredPoint (x : Position) (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) : ActualSO3NativeFixedLevel x :=
  ⟨nativeCotangentRotation g⁻¹ z.val.1,actualSO3NativeRecenteredPoint_moment x z g hg⟩

theorem actualSO3NativeRecenteredPoint_value (x : Position) (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    (actualSO3NativeRecenteredPoint x z g hg).val = nativeCotangentRotation g⁻¹ z.val.1 :=
  rfl

theorem actualSO3NativeRecenteredPoint_embed (x : Position) (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    letI := actualShiftedZeroMulAction x
    actualSO3NativeFixedLevelEmbed x (actualSO3NativeRecenteredPoint x z g hg) = g⁻¹ • z := by
  letI := actualShiftedZeroMulAction x
  apply Subtype.ext
  exact Prod.ext rfl (actualSO3NativeRecentered_orbitBase x z g hg).symm

#print axioms actualSO3NativeValueStabilizer_iff_axial
#print axioms actualSO3NativeValueStabilizer_iff_orbitBase
#print axioms actualSO3NativeFixedLevelEmbed_equivariant
#print axioms actualSO3NativeFixedLevelEmbed_orbitRel_iff
#print axioms actualSO3NativeRecenteredPoint_value
#print axioms actualSO3NativeRecenteredPoint_embed

end CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel
