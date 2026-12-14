import CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
Explicit comparison of the actual fixed coadjoint stabilizer quotient
with the actual signed shifted-zero SO(3) quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeFixedCoadjointLevel

def actualSO3NativeFixedLevelOrbitRel (x : Position) : Setoid (ActualSO3NativeFixedLevel x) :=
  letI := actualSO3NativeFixedLevelMulAction x
  MulAction.orbitRel (actualSO3NativeValueStabilizer x) (ActualSO3NativeFixedLevel x)

abbrev ActualSO3NativeFixedQuotient (x : Position) :=
  Quotient (actualSO3NativeFixedLevelOrbitRel x)

def actualSO3NativeFixedToShiftClass (x : Position) (q : ActualSO3NativeFixedLevel x) :
    ActualShiftGaugeOrbitQuotient x :=
  Quotient.mk'' (actualSO3NativeFixedLevelEmbed x q)

private theorem actualSO3NativeFixedToShiftClass_respects (x : Position) :
    ∀ q p : ActualSO3NativeFixedLevel x, actualSO3NativeFixedLevelOrbitRel x q p →
      actualSO3NativeFixedToShiftClass x q = actualSO3NativeFixedToShiftClass x p := by
  intro q p h
  exact Quotient.sound ((actualSO3NativeFixedLevelEmbed_orbitRel_iff x q p).mp h)

/-- Actual forward comparison of the original two orbit relations. -/
def actualSO3NativeFixedToShiftQuotient (x : Position) :
    ActualSO3NativeFixedQuotient x → ActualShiftGaugeOrbitQuotient x :=
  Quotient.lift (actualSO3NativeFixedToShiftClass x)
    (actualSO3NativeFixedToShiftClass_respects x)

theorem actualSO3NativeFixedToShiftQuotient_mk (x : Position)
    (q : ActualSO3NativeFixedLevel x) :
    actualSO3NativeFixedToShiftQuotient x (Quotient.mk'' q) =
      Quotient.mk'' (actualSO3NativeFixedLevelEmbed x q) :=
  rfl

/-- Any genuine recentering yields the original shifted class on the nose. -/
theorem actualSO3NativeFixedToShiftQuotient_recentered (x : Position)
    (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    actualSO3NativeFixedToShiftQuotient x (Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg)) =
      Quotient.mk'' z := by
  letI := actualShiftedZeroMulAction x
  rw [actualSO3NativeFixedToShiftQuotient_mk,actualSO3NativeRecenteredPoint_embed x z g hg]
  apply Quotient.sound
  change ∃ h : G, h • z = g⁻¹ • z
  exact ⟨g⁻¹,rfl⟩

theorem actualSO3NativeFixedToShiftQuotient_bijective (x : Position) :
    Bijective (actualSO3NativeFixedToShiftQuotient x) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b (fun q p h => ?_)
    have hg : actualShiftGaugeOrbitRel x (actualSO3NativeFixedLevelEmbed x q)
        (actualSO3NativeFixedLevelEmbed x p) := Quotient.exact h
    exact Quotient.sound ((actualSO3NativeFixedLevelEmbed_orbitRel_iff x q p).mpr hg)
  · intro a
    refine Quotient.inductionOn a (fun z => ?_)
    let g := actualOrbitRepresentative z.val.2
    have hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2 :=
      actualOrbitRepresentative_center z.val.2
    exact ⟨Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg),
      actualSO3NativeFixedToShiftQuotient_recentered x z g hg⟩

def actualSO3NativeFixedShiftEquiv (x : Position) :
    ActualSO3NativeFixedQuotient x ≃ ActualShiftGaugeOrbitQuotient x :=
  Equiv.ofBijective (actualSO3NativeFixedToShiftQuotient x)
    (actualSO3NativeFixedToShiftQuotient_bijective x)

/-- The actual inverse sends the shifted class to the class of the true
recentered original level point. Every eligible recentering gives the
same answer; there is no continuity claim for the pointwise recentering. -/
theorem actualSO3NativeFixedShiftEquiv_inverse_recentered (x : Position)
    (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    (actualSO3NativeFixedShiftEquiv x).symm (Quotient.mk'' z) =
      Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg) := by
  let E := actualSO3NativeFixedShiftEquiv x
  apply E.injective
  change E (E.symm (Quotient.mk'' z)) = E _
  rw [E.apply_symm_apply]
  exact (actualSO3NativeFixedToShiftQuotient_recentered x z g hg).symm

theorem actualSO3NativeRecentered_classes_eq (x : Position)
    (z : ActualShiftedZero x) (g k : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2)
    (hk : actualOrbitRotation x k (actualOrbitBase x) = z.val.2) :
    (Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg) : ActualSO3NativeFixedQuotient x) =
      Quotient.mk'' (actualSO3NativeRecenteredPoint x z k hk) :=
  (actualSO3NativeFixedShiftEquiv_inverse_recentered x z g hg).symm.trans
    (actualSO3NativeFixedShiftEquiv_inverse_recentered x z k hk)

theorem actualSO3NativeFixedToShiftQuotient_continuous (x : Position) :
    Continuous (actualSO3NativeFixedToShiftQuotient x) := by
  have h : Continuous (actualSO3NativeFixedToShiftClass x) :=
    continuous_quotient_mk'.comp (actualSO3NativeFixedLevelEmbed_continuous x)
  exact h.quotient_lift (actualSO3NativeFixedToShiftClass_respects x)

/-- Genuine fixed original phase representatives of every true (r,s).
This reuses the original physical section, which already has constant
orbit component equal to the real base x. -/
def actualSO3NativeFixedRadialSection {x : Position} (hx : x ≠ 0) (t : ActualShiftRadialPair) :
    ActualSO3NativeFixedLevel x := by
  let z := actualShiftGaugeSection hx t.1 t.2
  have h : actualSO3AngularDual z.val.1 - actualSO3NativeFixedValue x = 0 := z.property
  exact ⟨z.val.1,sub_eq_zero.mp h⟩

theorem actualSO3NativeFixedRadialSection_embed {x : Position} (hx : x ≠ 0)
    (t : ActualShiftRadialPair) :
    actualSO3NativeFixedLevelEmbed x (actualSO3NativeFixedRadialSection hx t) =
      actualShiftGaugeSection hx t.1 t.2 :=
  Subtype.ext rfl

theorem actualSO3NativeFixedRadialSection_continuous {x : Position} (hx : x ≠ 0) :
    Continuous (actualSO3NativeFixedRadialSection hx) := by
  have h : Continuous (fun t : ActualShiftRadialPair => (actualShiftGaugeSection hx t.1 t.2).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (actualShiftGaugeSection_continuous hx))
  exact h.subtype_mk _

/-- The inverse comparison also equals the class of the actual continuous
physical section of the (r,s) map, proving continuity without choosing a
globally continuous native rotation to recenter arbitrary orbit points. -/
theorem actualSO3NativeFixedShiftEquiv_inverse_radial {x : Position} (hx : x ≠ 0)
    (q : ActualShiftGaugeOrbitQuotient x) :
    (actualSO3NativeFixedShiftEquiv x).symm q =
      Quotient.mk'' (actualSO3NativeFixedRadialSection hx (actualShiftGaugeOrbitHomeomorph hx q)) := by
  let E := actualSO3NativeFixedShiftEquiv x
  let H := actualShiftGaugeOrbitHomeomorph hx
  let t := H q
  apply E.injective
  change E (E.symm q) = actualSO3NativeFixedToShiftQuotient x
    (Quotient.mk'' (actualSO3NativeFixedRadialSection hx t))
  rw [E.apply_symm_apply,actualSO3NativeFixedToShiftQuotient_mk,actualSO3NativeFixedRadialSection_embed]
  exact (((actualShiftGaugeOrbitHomeomorph_symm_apply hx t).symm).trans (H.symm_apply_apply q)).symm

/-- Actual comparison of the inherited native orbit topologies, with an
explicit representative inverse. No smooth structure on the fixed-level
quotient is installed by this construction. -/
def actualSO3NativeFixedShiftHomeomorph {x : Position} (hx : x ≠ 0) :
    ActualSO3NativeFixedQuotient x ≃ₜ ActualShiftGaugeOrbitQuotient x where
  toEquiv := actualSO3NativeFixedShiftEquiv x
  continuous_toFun := actualSO3NativeFixedToShiftQuotient_continuous x
  continuous_invFun := by
    have h : Continuous (fun q : ActualShiftGaugeOrbitQuotient x =>
        (Quotient.mk'' (actualSO3NativeFixedRadialSection hx (actualShiftGaugeOrbitHomeomorph hx q)) :
          ActualSO3NativeFixedQuotient x)) := continuous_quotient_mk'.comp
      ((actualSO3NativeFixedRadialSection_continuous hx).comp
        (actualShiftGaugeOrbitHomeomorph hx).continuous_toFun)
    apply h.congr
    intro q
    exact (actualSO3NativeFixedShiftEquiv_inverse_radial hx q).symm

theorem actualSO3NativeFixedShiftHomeomorph_mk {x : Position} (hx : x ≠ 0)
    (q : ActualSO3NativeFixedLevel x) :
    actualSO3NativeFixedShiftHomeomorph hx (Quotient.mk'' q) =
      Quotient.mk'' (actualSO3NativeFixedLevelEmbed x q) :=
  rfl

theorem actualSO3NativeFixedShiftHomeomorph_inverse_mk {x : Position} (hx : x ≠ 0)
    (z : ActualShiftedZero x) (g : G)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    (actualSO3NativeFixedShiftHomeomorph hx).symm (Quotient.mk'' z) =
      Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg) :=
  actualSO3NativeFixedShiftEquiv_inverse_recentered x z g hg

#print axioms actualSO3NativeFixedToShiftQuotient_mk
#print axioms actualSO3NativeFixedToShiftQuotient_bijective
#print axioms actualSO3NativeRecentered_classes_eq
#print axioms actualSO3NativeFixedShiftEquiv_inverse_radial
#print axioms actualSO3NativeFixedShiftHomeomorph
#print axioms actualSO3NativeFixedShiftHomeomorph_mk
#print axioms actualSO3NativeFixedShiftHomeomorph_inverse_mk

end CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison
