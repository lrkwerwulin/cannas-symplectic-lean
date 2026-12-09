import CannasHarness.CodexAIGCUnnumbered29QuotientTopology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Chapter 29: the actual kernel-orbit quotient is Hausdorff and second
countable. Compactness is needed only for the acting kernel, not for the
space on which it acts. No chart or new quotient model is introduced. -/
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n d : ℕ}

/-- The literal lattice torus projection is continuous. -/
theorem ch29TorusProjection_continuous (v : Fin d → Fin n → ℤ) :
    Continuous (torusProjection v) := by
  refine continuous_pi fun j => ?_
  change Continuous (fun a : Fin d → Circle => ∏ i : Fin d, a i ^ v i j)
  exact continuous_finset_prod _ fun i _ =>
    (continuous_zpow (v i j)).comp (continuous_apply i)

/-- The kernel of the actual torus projection is a compact torus subgroup
as a subspace. No connectedness or freeness assumption is needed. -/
theorem ch29KernelTorus_isCompact (v : Fin d → Fin n → ℤ) :
    IsCompact {a : Fin d → Circle | torusProjection v a = 1} :=
  (isClosed_eq (ch29TorusProjection_continuous v) continuous_const).isCompact

/-- Joint continuity of the original diagonal action on actual level points. -/
theorem ch29DiagonalOnLevel_jointContinuous (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Continuous (fun p : (Fin d → Circle) × zeroLevel v bounds =>
      ch29DiagonalOnLevel v bounds p.1 p.2) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The actual orbit relation is closed. It is the projection of the closed
action graph restricted to the compact true kernel. -/
theorem ch29KernelOrbitSetoid_isClosed (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    IsClosed {p : zeroLevel v bounds × zeroLevel v bounds |
      (ch29KernelOrbitSetoid v bounds).r p.1 p.2} := by
  let K := {a : Fin d → Circle | torusProjection v a = 1}
  let Z := zeroLevel v bounds
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (ch29KernelTorus_isCompact v)
  let P : Set (K × (Z × Z)) :=
    {p | ch29DiagonalOnLevel v bounds p.1.1 p.2.1 = p.2.2}
  have hP : IsClosed P :=
    isClosed_eq ((ch29DiagonalOnLevel_jointContinuous v bounds).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))) (continuous_snd.comp continuous_snd)
  have him : Prod.snd '' P = {p : Z × Z | (ch29KernelOrbitSetoid v bounds).r p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨⟨a,z,w⟩,hq,rfl⟩
      exact ⟨a.1,a.2,congrArg Subtype.val hq⟩
    · rintro ⟨a, ha, hz⟩
      exact ⟨(⟨a,ha⟩,p), Subtype.ext hz, rfl⟩
  rw [← him]
  exact isClosedMap_snd_of_compactSpace _ hP

/-- The original orbit projection is a surjective open quotient map. -/
theorem ch29KernelOrbitQuotient_isOpenQuotientMap (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    IsOpenQuotientMap (Quotient.mk (ch29KernelOrbitSetoid v bounds)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', ch29KernelOrbitQuotient_isOpenMap v bounds⟩

/-- The actual Delzant quotient is Hausdorff, since the open quotient
projection has a closed kernel relation. -/
theorem ch29KernelOrbitQuotient_t2Space (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    T2Space (ch29KernelOrbitQuotient v bounds) := by
  apply (t2Space_iff_of_isOpenQuotientMap (ch29KernelOrbitQuotient_isOpenQuotientMap v bounds)).mpr
  convert ch29KernelOrbitSetoid_isClosed v bounds using 1
  ext p
  change Quotient.mk (ch29KernelOrbitSetoid v bounds) p.1 =
      Quotient.mk (ch29KernelOrbitSetoid v bounds) p.2 ↔
        (ch29KernelOrbitSetoid v bounds).r p.1 p.2
  exact ⟨fun h => Quotient.exact h,
    fun h => @Quotient.sound _ (ch29KernelOrbitSetoid v bounds) p.1 p.2 h⟩

/-- Second countability descends to the actual orbit quotient along its
open projection, from the finite-dimensional complex level subspace. -/
theorem ch29KernelOrbitQuotient_secondCountableTopology
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    SecondCountableTopology (ch29KernelOrbitQuotient v bounds) :=
  TopologicalSpace.Quotient.secondCountableTopology (ch29KernelOrbitQuotient_isOpenMap v bounds)

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29TorusProjection_continuous
#print axioms CannasHarness.Delzant.ch29KernelTorus_isCompact
#print axioms CannasHarness.Delzant.ch29DiagonalOnLevel_jointContinuous
#print axioms CannasHarness.Delzant.ch29KernelOrbitSetoid_isClosed
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_isOpenQuotientMap
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_t2Space
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_secondCountableTopology
