import CannasHarness.Chapter05OriginalChiOrientation
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
namespace CannasHarness.Smooth.Ch05OriginalChiCircle
open Ch05OriginalChiOrientation

/-- EXACT extra content of the book's instruction "Use χ to identify
R/Z with the image curve X" (physical39:b005): χ separates period classes.
NOT derived from 1-periodicity, unit speed or strict convexity. -/
def BookOneTurnIdentification (χ:ℝ→ℂ):Prop :=
  ∀a b:ℝ,χ a=χ b → (a:AddCircle (1:ℝ))=(b:AddCircle (1:ℝ))

def originalChiLift (χ:ℝ→ℂ) (hp:Function.Periodic χ 1):AddCircle (1:ℝ)→ℂ := hp.lift

theorem originalChiLift_coe (χ:ℝ→ℂ) (hp:Function.Periodic χ 1) (a:ℝ):
    originalChiLift χ hp (a:AddCircle (1:ℝ))=χ a := rfl

theorem originalChiLift_frontier (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (q:AddCircle (1:ℝ)):
    originalChiLift χ hp q∈frontier K := by
  refine Quotient.inductionOn' q (fun a => ?_)
  change χ a∈frontier K
  exact hb ▸ mem_range_self a

theorem continuous_originalChiLift (χ:ℝ→ℂ) (hc:Continuous χ) (hp:Function.Periodic χ 1):
    Continuous (originalChiLift χ hp) := by
  unfold originalChiLift Function.Periodic.lift
  exact hc.quotient_liftOn' _

def chiCircleMap (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (hp:Function.Periodic χ 1):
    AddCircle (1:ℝ)→frontier K:=
  fun q => ⟨originalChiLift χ hp q,originalChiLift_frontier K χ hb hp q⟩

theorem chiCircleMap_coe (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (a:ℝ):
    chiCircleMap K χ hb hp (a:AddCircle (1:ℝ))=originalBoundaryPoint K χ hb a := rfl

theorem chiCircleMap_surjective (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1):Function.Surjective (chiCircleMap K χ hb hp) := by
  intro p
  obtain ⟨a,ha⟩:∃a,χ a=p.1:=by rw [←mem_range,hb];exact p.2
  exact ⟨(a:AddCircle (1:ℝ)),Subtype.ext ha⟩

theorem chiCircleMap_injective (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ):
    Function.Injective (chiCircleMap K χ hb hp) := by
  intro x y
  refine Quotient.inductionOn' x (fun a => ?_)
  refine Quotient.inductionOn' y (fun b => ?_)
  intro h
  exact hId a b (congrArg Subtype.val h)

theorem chiCircleMap_injective_iff_oneTurn (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1):
    Function.Injective (chiCircleMap K χ hb hp) ↔ BookOneTurnIdentification χ := by
  constructor
  · intro h a b hab
    exact h (Subtype.ext hab)
  · exact chiCircleMap_injective K χ hb hp

/-- Genuine literal χ-induced Homeomorph, using precisely the book's
one-turn IDENTIFICATION clause, not silently assuming periodic implies
injective. The inverse continuity is actually derived by compact/T2. -/
def chiCircleHomeomorph (K:Set ℂ) (χ:ℝ→ℂ) (hc:Continuous χ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ):AddCircle (1:ℝ)≃ₜfrontier K := by
  let e:=Equiv.ofBijective (chiCircleMap K χ hb hp)
    ⟨chiCircleMap_injective K χ hb hp hId,chiCircleMap_surjective K χ hb hp⟩
  have he:Continuous e:=(continuous_originalChiLift χ hc hp).subtype_mk _
  exact he.homeoOfEquivCompactToT2

theorem chiCircleHomeomorph_coe (K:Set ℂ) (χ:ℝ→ℂ) (hc:Continuous χ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ) (a:ℝ):
    chiCircleHomeomorph K χ hc hb hp hId (a:AddCircle (1:ℝ))=originalBoundaryPoint K χ hb a := rfl

theorem chiCircleHomeomorph_inverse_at_parameter (K:Set ℂ) (χ:ℝ→ℂ) (hc:Continuous χ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ) (p:frontier K) (a:ℝ) (ha:χ a=p.1):
    (chiCircleHomeomorph K χ hc hb hp hId).symm p=(a:AddCircle (1:ℝ)) := by
  apply (chiCircleHomeomorph K χ hc hb hp hId).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext ha.symm

/-- A formal obstruction, not a concrete full geometric counterexample:
ANY half-periodic χ fails the one-turn identification. Thus that clause
must be kept separate; it cannot be extracted from period1 alone. -/
theorem half_period_not_oneTurn (χ:ℝ→ℂ) (hh:Function.Periodic χ (1/2:ℝ)):
    ¬BookOneTurnIdentification χ := by
  intro hId
  have he:χ 0=χ (1/2:ℝ):=by simpa only [zero_add] using (hh 0).symm
  have hq:(0:AddCircle (1:ℝ))=((1/2:ℝ):AddCircle (1:ℝ)):=hId 0 (1/2) he
  have h0:(0:ℝ)∈Ico (0:ℝ) (0+1):=by norm_num
  have h1:(1/2:ℝ)∈Ico (0:ℝ) (0+1):=by norm_num
  have hbad:(0:ℝ)=(1/2:ℝ):=(AddCircle.coe_eq_coe_iff_of_mem_Ico h0 h1).1 hq
  norm_num at hbad

#print axioms originalChiLift_coe
#print axioms originalChiLift_frontier
#print axioms continuous_originalChiLift
#print axioms chiCircleMap_coe
#print axioms chiCircleMap_surjective
#print axioms chiCircleMap_injective
#print axioms chiCircleMap_injective_iff_oneTurn
#print axioms chiCircleHomeomorph
#print axioms chiCircleHomeomorph_coe
#print axioms chiCircleHomeomorph_inverse_at_parameter
#print axioms half_period_not_oneTurn
end CannasHarness.Smooth.Ch05OriginalChiCircle
