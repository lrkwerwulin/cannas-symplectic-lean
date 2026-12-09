import CannasHarness.CodexAIGCUnnumbered29GlobalHamiltonianBridge
import CannasHarness.CodexAIGCUnnumbered29Connectedness

/-! §29.4 PDF196:b002: the Delzant polytope is the topological orbit space
of the actual residual torus action on the actual kernel quotient. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Delzant
variable {d n : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

@[reducible] def ch29ResidualMulAction (ht : Function.Surjective (torusProjection v)) :
    MulAction (Fin n → Circle) (ch29KernelOrbitQuotient v bounds) where
  smul := ch29ResidualOnClasses v bounds ht
  one_smul := (ch29ResidualOnClasses_laws v bounds ht).1
  mul_smul := (ch29ResidualOnClasses_laws v bounds ht).2

def ch29ResidualOrbitSetoid (ht : Function.Surjective (torusProjection v)) :
    Setoid (ch29KernelOrbitQuotient v bounds) :=
  letI := ch29ResidualMulAction (bounds := bounds) ht
  MulAction.orbitRel (Fin n → Circle) (ch29KernelOrbitQuotient v bounds)

abbrev ch29ResidualOrbitSpace (ht : Function.Surjective (torusProjection v)) :=
  Quotient (ch29ResidualOrbitSetoid (bounds := bounds) ht)

theorem ch29ResidualOrbitSetoid_iff (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) (x y : ch29KernelOrbitQuotient v bounds) :
    (ch29ResidualOrbitSetoid ht).r x y ↔
      ch29OrbitQuotientMoment v bounds hs x = ch29OrbitQuotientMoment v bounds hs y := by
  change (∃ a : Fin n → Circle, ch29ResidualOnClasses v bounds ht a y = x) ↔ _
  exact (ch29OrbitQuotientMoment_eq_iff_residualOrbit v bounds hs ht y x).symm.trans eq_comm

def ch29MomentIntoPolytope (hs : Function.Surjective (ch28RealProjection v))
    (x : ch29KernelOrbitQuotient v bounds) : halfspacePolytope v bounds :=
  ⟨ch29OrbitQuotientMoment v bounds hs x,by
    rw [← ch29OrbitQuotientMoment_range v bounds hs]
    exact mem_range_self x⟩

def ch29ResidualOrbitToPolytope (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) :
    ch29ResidualOrbitSpace (bounds := bounds) ht → halfspacePolytope v bounds :=
  Quotient.lift (ch29MomentIntoPolytope hs) (fun x y h =>
    Subtype.ext ((ch29ResidualOrbitSetoid_iff hs ht x y).mp h))

theorem ch29ResidualOrbitToPolytope_bijective (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) :
    Function.Bijective (ch29ResidualOrbitToPolytope (bounds := bounds) hs ht) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        intro he
        exact Quotient.sound ((ch29ResidualOrbitSetoid_iff hs ht a b).mpr
          (congrArg Subtype.val he))
  · intro x
    obtain ⟨x,hx⟩ := x
    rw [← ch29OrbitQuotientMoment_range v bounds hs] at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨Quotient.mk _ y,Subtype.ext hy⟩

def ch29ResidualOrbitHomeomorph
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) :
    ch29ResidualOrbitSpace (bounds := bounds) ht ≃ₜ halfspacePolytope v bounds := by
  letI : CompactSpace (ch29KernelOrbitQuotient v bounds) :=
    (ch29KernelOrbitQuotient_compact_pathConnected_of_delzant v bounds hD).1
  let e := Equiv.ofBijective _ (ch29ResidualOrbitToPolytope_bijective (bounds := bounds) hs ht)
  have hcont : Continuous (ch29ResidualOrbitToPolytope (bounds := bounds) hs ht) := by
    have hμ := ch29OrbitQuotientMoment_contMDiff hD hF hs
    letI := ch29VertexChartedSpace hD hF
    exact continuous_quot_lift _ (hμ.continuous.subtype_mk _)
  exact e.toHomeomorphOfContinuousClosed hcont hcont.isClosedMap

theorem ch29ResidualOrbitHomeomorph_compute
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) (x : ch29KernelOrbitQuotient v bounds) :
    (ch29ResidualOrbitHomeomorph hD hF hs ht (Quotient.mk _ x)).1 =
      ch29OrbitQuotientMoment v bounds hs x := rfl

/-- Concrete §29.4 corollary with only the original Delzant input; both
projection surjectivities follow from the verified primitive facet geometry. -/
def ch29ResidualOrbitHomeomorph_of_delzant
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ch29ResidualOrbitSpace (bounds := bounds)
      (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1
      ≃ₜ halfspacePolytope v bounds :=
  ch29ResidualOrbitHomeomorph hD hF
    (ch28Projection_surjective_of_delzant v bounds hD hF).2
    (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1

#print axioms ch29ResidualOrbitHomeomorph_of_delzant
#print axioms ch29ResidualOrbitHomeomorph
#print axioms ch29ResidualOrbitHomeomorph_compute
end CannasHarness.Delzant
