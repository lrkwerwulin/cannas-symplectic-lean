import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.Proper.Basic

/-! Cannas §24.4 b013: the literal fixed level modulo its value
stabilizer and the entire orbit-saturated level modulo the compact
group have the same quotient topology. No compactness of either
level or of the ambient space is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Function

namespace CannasHarness.Chapter24ActualLevelSaturation

variable {G M V : Type*} [Group G] [MulAction G M] [MulAction G V]
variable (μ : M → V) (ξ : V)
variable (hμ : ∀ (g : G) (x : M), μ (g • x) = g • μ x)

/-- The actual fiber and the restricted action of the value stabilizer. -/
def fixedLevel : SubMulAction (MulAction.stabilizer G ξ) M where
  carrier := μ ⁻¹' {ξ}
  smul_mem' g x hx := by
    change μ ((g : G) • x) = ξ
    change μ x = ξ at hx
    rw [hμ,hx]
    exact (MulAction.mem_stabilizer_iff (a := ξ)).mp g.property

/-- The actual inverse image of the orbit of the value, with the full
group action and the inherited ambient topology. -/
def saturatedLevel : SubMulAction G M where
  carrier := μ ⁻¹' MulAction.orbit G ξ
  smul_mem' g x hx := by
    change μ (g • x) ∈ MulAction.orbit G ξ
    obtain ⟨k,hk⟩ := hx
    refine ⟨g*k, ?_⟩
    change k • ξ = μ x at hk
    change (g*k) • ξ = μ (g • x)
    rw [mul_smul,hk,hμ]

local notation "L" => fixedLevel μ ξ hμ
local notation "S" => saturatedLevel μ ξ hμ

abbrev FixedLevelQuotient := Quotient (MulAction.orbitRel (MulAction.stabilizer G ξ) L)
abbrev SaturatedLevelQuotient := Quotient (MulAction.orbitRel G S)
local notation "qL" => Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G ξ) L)
local notation "qS" => Quotient.mk (MulAction.orbitRel G S)

/-- The comparison on representatives is precisely literal inclusion. -/
def includeLevel (a : L) : S :=
  ⟨a.val, ⟨1, (one_smul G ξ).trans a.property.symm⟩⟩

theorem includeLevel_orbitRel_iff (a b : L) :
    MulAction.orbitRel G S (includeLevel μ ξ hμ a) (includeLevel μ ξ hμ b) ↔
      MulAction.orbitRel (MulAction.stabilizer G ξ) L a b := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp h
    have hh : g • b.val = a.val := congrArg (fun z : S ↦ z.val) hg
    have ha : μ a.val = ξ := a.property
    have hb : μ b.val = ξ := b.property
    have hfix : g • ξ = ξ := calc
      g • ξ = g • μ b.val := congrArg (g • ·) hb.symm
      _ = μ (g • b.val) := (hμ g b.val).symm
      _ = μ a.val := congrArg μ hh
      _ = ξ := ha
    let k : MulAction.stabilizer G ξ := ⟨g,hfix⟩
    exact MulAction.orbitRel_apply.mpr ⟨k,Subtype.ext hh⟩
  · intro h
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp h
    exact MulAction.orbitRel_apply.mpr ⟨g.val,Subtype.ext (congrArg (fun z : L ↦ z.val) hg)⟩

def includeLevelQuotient : FixedLevelQuotient μ ξ hμ → SaturatedLevelQuotient μ ξ hμ :=
  Quotient.map (includeLevel μ ξ hμ) (fun a b ↦ (includeLevel_orbitRel_iff μ ξ hμ a b).2)

theorem includeLevelQuotient_mk (a : L) :
    includeLevelQuotient μ ξ hμ (qL a) = qS (includeLevel μ ξ hμ a) := rfl

theorem includeLevelQuotient_bijective : Bijective (includeLevelQuotient μ ξ hμ) := by
  refine ⟨?_,?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' ?_
    intro a b hab
    exact Quotient.sound ((includeLevel_orbitRel_iff μ ξ hμ a b).1 (Quotient.exact hab))
  · intro q
    refine Quotient.inductionOn q ?_
    intro y
    obtain ⟨g,hg⟩ : ∃ g : G, g • ξ = μ y.val := y.property
    have hf : μ (g⁻¹ • y.val) = ξ := by rw [hμ,← hg,inv_smul_smul]
    let x : L := ⟨g⁻¹ • y.val,hf⟩
    refine ⟨qL x,Quotient.sound (MulAction.orbitRel_apply.mpr ?_)⟩
    exact ⟨g⁻¹,Subtype.ext rfl⟩

variable [TopologicalSpace M]

theorem includeLevelQuotient_continuous : Continuous (includeLevelQuotient μ ξ hμ) :=
  (continuous_subtype_val.subtype_mk _ :
    Continuous (includeLevel μ ξ hμ : L → S)).quotient_map' _

section ClosedSaturation

variable [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G M] [CompactSpace G]

private def actionTransport : G × M ≃ₜ G × M where
  toFun p := (p.1,p.1 • p.2)
  invFun p := (p.1,p.1⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_fst.smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd)

/-- Saturating a closed set under a compact action preserves closedness
over any ambient M. The compact projection is in the group variable. -/
theorem isClosed_compactSaturation (A : Set M) (hA : IsClosed A) :
    IsClosed {y : M | ∃ (g : G) (x : M), x ∈ A ∧ g • x = y} := by
  have he : {y : M | ∃ (g : G) (x : M), x ∈ A ∧ g • x = y} =
      Prod.snd '' ((actionTransport (G := G) (M := M)) '' (Prod.snd ⁻¹' A)) := by
    ext y
    constructor
    · rintro ⟨g,x,hx,rfl⟩
      exact ⟨(g,g • x),⟨(g,x),hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨⟨g,x⟩,hx,rfl⟩,rfl⟩
      exact ⟨g,x,hx,rfl⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ ((Homeomorph.isClosed_image _).mpr
    (hA.preimage continuous_snd))

variable [TopologicalSpace V] [T1Space V]

theorem includeLevelQuotient_closed (hCont : Continuous μ) :
    IsClosedMap (includeLevelQuotient μ ξ hμ) := by
  intro C hC
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G S)).isClosed_preimage.mp
  let K : Set L := (qL : L → FixedLevelQuotient μ ξ hμ) ⁻¹' C
  have hK : IsClosed K := hC.preimage continuous_quotient_mk'
  have hL : IsClosed (L : Set M) := isClosed_singleton.preimage hCont
  let A : Set M := Subtype.val '' K
  have hA : IsClosed A := hL.isClosedMap_subtype_val K hK
  let SatA : Set M := {y | ∃ (g : G) (x : M), x ∈ A ∧ g • x = y}
  have hSat : IsClosed SatA := isClosed_compactSaturation A hA
  have he : (qS : S → SaturatedLevelQuotient μ ξ hμ) ⁻¹'
      (includeLevelQuotient μ ξ hμ '' C) = Subtype.val ⁻¹' SatA := by
    ext y
    constructor
    · rintro ⟨q,hq,heq⟩
      revert hq heq
      refine Quotient.inductionOn q ?_
      intro a ha h
      obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h.symm)
      exact ⟨g,a.val,⟨a,ha,rfl⟩,congrArg (fun z : S ↦ z.val) hg⟩
    · rintro ⟨g,_,⟨a,ha,rfl⟩,hg⟩
      refine ⟨qL a, ha, Quotient.sound (MulAction.orbitRel_apply.mpr ?_)⟩
      refine ⟨g⁻¹,Subtype.ext ?_⟩
      change g⁻¹ • y.val = a.val
      rw [← hg,inv_smul_smul]
  change IsClosed ((qS : S → SaturatedLevelQuotient μ ξ hμ) ⁻¹'
    (includeLevelQuotient μ ξ hμ '' C))
  rw [he]
  exact hSat.preimage continuous_subtype_val

/-- The actual comparison of the two quotients in b013. The forward
map is induced by inclusion, with no smooth or symplectic claim. -/
def fixedToSaturatedQuotientHomeomorph (hCont : Continuous μ) :
    FixedLevelQuotient μ ξ hμ ≃ₜ SaturatedLevelQuotient μ ξ hμ :=
  (Equiv.ofBijective _ (includeLevelQuotient_bijective μ ξ hμ)).toHomeomorphOfContinuousClosed
    (includeLevelQuotient_continuous μ ξ hμ) (includeLevelQuotient_closed μ ξ hμ hCont)

theorem fixedToSaturatedQuotientHomeomorph_mk (hCont : Continuous μ) (a : L) :
    fixedToSaturatedQuotientHomeomorph μ ξ hμ hCont (qL a) =
      qS (includeLevel μ ξ hμ a) := rfl

end ClosedSaturation

#print axioms includeLevel_orbitRel_iff
#print axioms includeLevelQuotient_bijective
#print axioms isClosed_compactSaturation
#print axioms includeLevelQuotient_closed
#print axioms fixedToSaturatedQuotientHomeomorph_mk
end CannasHarness.Chapter24ActualLevelSaturation

