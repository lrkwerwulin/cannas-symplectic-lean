import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.SeparatedMap
import Mathlib.Data.Set.Card

/-! Strict GLOBAL support: compactness plus actual local injectivity
proves discrete finite fibers, and one uniform finite cardinal bound.
This does not prove one-point fibers or global injectivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28CompactLocallyInjectiveFibers
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : X→Y) (hLoc : IsLocallyInjective f)

include hLoc
omit [TopologicalSpace Y] in
theorem actual_fiber_discrete (y : Y) : IsDiscrete (f ⁻¹' {y}) := by
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,hxU,hInj⟩ := hLoc x
  refine ⟨U,hU,?_⟩
  ext z
  constructor
  · intro hz
    exact mem_singleton_iff.mpr (hInj hz.1 hxU (hz.2.trans hx.symm))
  · rintro rfl
    exact ⟨hxU,hx⟩

theorem actual_fiber_finite [CompactSpace X] [T1Space Y] (hf : Continuous f) (y : Y) :
    (f ⁻¹' {y}).Finite :=
  (isClosed_singleton.preimage hf).isCompact.finite (actual_fiber_discrete f hLoc y)

omit [TopologicalSpace Y] in
/-- Compactness yields ONE finite bound valid for every target fiber.
No surjectivity, connectedness or global injectivity is assumed. -/
theorem exists_uniform_fiber_card_bound [CompactSpace X] :
    ∃N : ℕ,∀y : Y,(f ⁻¹' {y}).ncard≤N := by
  classical
  choose U hU hxU hInj using hLoc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro x _
    exact mem_iUnion.mpr ⟨x,hxU x⟩)
  refine ⟨s.card,?_⟩
  intro y
  have hIndex (x : f ⁻¹' {y}) : ∃i : X,i∈s ∧ x.val∈U i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x.val))
    obtain ⟨his,hix⟩ := mem_iUnion.mp hi
    exact ⟨i,his,hix⟩
  choose i hi hx using hIndex
  let code : (f ⁻¹' {y})→s := fun x ↦ ⟨i x,hi x⟩
  have hc : Function.Injective code := by
    intro x z he
    have heq : i x=i z := congrArg Subtype.val he
    apply Subtype.ext
    exact hInj (i x) (hx x) (heq ▸ hx z) (x.property.trans z.property.symm)
  letI : Fintype (f ⁻¹' {y}) := Fintype.ofInjective code hc
  have hcard := Fintype.card_le_of_injective code hc
  simpa only [Set.fintypeCard_eq_ncard,Fintype.card_coe] using hcard

end CannasHarness.Chapter28CompactLocallyInjectiveFibers
