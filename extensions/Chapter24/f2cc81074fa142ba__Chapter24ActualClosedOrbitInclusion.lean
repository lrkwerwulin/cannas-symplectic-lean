import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Homeomorph.Lemmas

/-! A closed equivariant inclusion induces a closed embedding on the
actual orbit quotients. The quotient topology argument controls the
saturation of every closed set, not just representative bijectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualClosedOrbitInclusion

variable {Γ A B : Type*} [Group Γ] [MulAction Γ A] [MulAction Γ B]
variable (f : A → B) (he : ∀ (g : Γ) (a : A), f (g • a) = g • f a)

local notation "qA" => Quotient.mk (MulAction.orbitRel Γ A)
local notation "qB" => Quotient.mk (MulAction.orbitRel Γ B)

include he in
private theorem orbitRel_map {a a' : A} (ha : MulAction.orbitRel Γ A a a') :
    MulAction.orbitRel Γ B (f a) (f a') := by
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp ha
  exact MulAction.orbitRel_apply.mpr ⟨g,(he g a').symm.trans (congrArg f hg)⟩

def orbitInduced : Quotient (MulAction.orbitRel Γ A) → Quotient (MulAction.orbitRel Γ B) :=
  Quotient.map f (fun _ _ h ↦ orbitRel_map f he h)

theorem orbitInduced_mk (a : A) : orbitInduced f he (qA a) = qB (f a) := rfl

theorem orbitInduced_injective (hi : Injective f) :
    Injective (orbitInduced f he) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b h
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    ⟨g,hi ((he g b).trans hg)⟩)

theorem orbitInduced_surjective (hs : Surjective f) :
    Surjective (orbitInduced f he) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro b
  obtain ⟨a,rfl⟩ := hs b
  exact ⟨qA a,rfl⟩

variable [TopologicalSpace A] [TopologicalSpace B]

theorem orbitInduced_continuous (hc : Continuous f) :
    Continuous (orbitInduced f he) :=
  hc.quotient_map' _

theorem orbitInduced_isClosedMap (hf : IsClosedMap f) :
    IsClosedMap (orbitInduced f he) := by
  intro C hC
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel Γ B)).isClosed_preimage.mp
  let K : Set A := qA ⁻¹' C
  have hK : IsClosed K := hC.preimage continuous_quot_mk
  have heq : qB ⁻¹' (orbitInduced f he '' C) = f '' K := by
    ext b
    constructor
    · rintro ⟨p,hp,hb⟩
      revert hp hb
      refine Quotient.inductionOn p ?_
      intro a hA h
      obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h.symm)
      have hs : qA (g • a) = qA a :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
      exact ⟨g • a,by change qA (g • a) ∈ C; rwa [hs],(he g a).trans hg⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨qA a,ha,rfl⟩
  change IsClosed (qB ⁻¹' (orbitInduced f he '' C))
  rw [heq]
  exact hf K hK

theorem orbitInduced_closedEmbedding (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (orbitInduced f he) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (orbitInduced_continuous f he hf.continuous) (orbitInduced_injective f he hf.injective)
    (orbitInduced_isClosedMap f he hf.isClosedMap)

/-- Forward is the literal orbit map into the specified subspace of
the actual ambient quotient. -/
def orbitInducedSubspaceHomeomorph (S : Set (Quotient (MulAction.orbitRel Γ B)))
    (hf : IsClosedEmbedding f) (hS : range (orbitInduced f he) = S) :
    Quotient (MulAction.orbitRel Γ A) ≃ₜ S :=
  (orbitInduced_closedEmbedding f he hf).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS)

theorem orbitInducedSubspaceHomeomorph_mk (S : Set (Quotient (MulAction.orbitRel Γ B)))
    (hf : IsClosedEmbedding f) (hS : range (orbitInduced f he) = S) (a : A) :
    (orbitInducedSubspaceHomeomorph f he S hf hS (qA a)).val = qB (f a) := rfl

/-- This corollary is used only after an actual equivariant
homeomorphism of the intermediate levels has been constructed. -/
def orbitInducedFullHomeomorph (e : A ≃ₜ B) (h : ∀ (g : Γ) (a : A), e (g • a) = g • e a) :
    Quotient (MulAction.orbitRel Γ A) ≃ₜ Quotient (MulAction.orbitRel Γ B) :=
  (orbitInduced_closedEmbedding e h e.isClosedEmbedding).isEmbedding.toHomeomorphOfSurjective
    (orbitInduced_surjective e h e.surjective)

theorem orbitInducedFullHomeomorph_mk (e : A ≃ₜ B)
    (h : ∀ (g : Γ) (a : A), e (g • a) = g • e a) (a : A) :
    orbitInducedFullHomeomorph e h (qA a) = qB (e a) := rfl

#print axioms orbitInduced_injective
#print axioms orbitInduced_closedEmbedding
#print axioms orbitInducedSubspaceHomeomorph_mk
#print axioms orbitInducedFullHomeomorph_mk
end CannasHarness.Chapter24ActualClosedOrbitInclusion

