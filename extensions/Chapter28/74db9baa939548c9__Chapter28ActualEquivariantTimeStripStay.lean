import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
open Set Filter
open scoped Topology
namespace CannasHarness.Chapter28ActualEquivariantTimeStripStay

variable {G M:Type*} [TopologicalSpace M]
local notation "I" => Icc (0:ℝ) 1

/-- The genuine set of points whose whole closed time path
stays in an open carrier is itself open. No common initial
neighborhood is supplied, even if the ambient space is not compact. -/
theorem actualTimeStripStay_open
    (F:ℝ×M→M) (hF:Continuous F) (V:Set M) (hV:IsOpen V) :
    IsOpen {p:M|∀t∈I,F (t,p)∈V} := by
  let W : Set M := {p:M|∀t∈I,F (t,p)∈V}
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hh : I×ˢ({p}:Set M)⊆F ⁻¹' V := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx' : x=p := mem_singleton_iff.mp hx
    subst x
    exact hp t ht
  obtain ⟨U,V₀,_,hV₀,hIU,hpV,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hV.preimage hF) hh
  have hm : V₀⊆W := by
    intro x hx t ht
    exact hUV ⟨hIU ht,hx⟩
  exact mem_of_superset (hV₀.mem_nhds (hpV (mem_singleton p))) hm

/-- For the actual path family fixing its original center and
commuting with the original action, the true common initial
domain is open and invariant, contains that entire center,
and lies in the original physical carrier. -/
theorem exists_actualEquivariantTimeStripStay
    (F:ℝ×M→M) (hF:Continuous F) (act:G→M→M)
    (Z V:Set M) (hV:IsOpen V) (hZV:Z⊆V)
    (hAct:∀g:G,∀p∈V,act g p∈V)
    (hStart:∀p:M,F (0,p)=p)
    (hFix:∀p∈Z,∀t∈I,F (t,p)=p)
    (hEq:∀t∈I,∀g:G,∀p:M,F (t,act g p)=act g (F (t,p))) :
    ∃W:Set M,IsOpen W ∧ Z⊆W ∧ W⊆V ∧
      (∀g:G,∀p∈W,act g p∈W) ∧
      ∀p∈W,∀t∈I,F (t,p)∈V := by
  let W : Set M := {p:M|∀t∈I,F (t,p)∈V}
  refine ⟨W,actualTimeStripStay_open F hF V hV,?_,?_,?_,fun _ hp↦hp⟩
  · intro p hp t ht
    rw [hFix p hp t ht]
    exact hZV hp
  · intro p hp
    have h : F (0,p)∈V := hp 0 ⟨le_rfl,zero_le_one⟩
    rwa [hStart p] at h
  · intro g p hp t ht
    rw [hEq t ht g p]
    exact hAct g _ (hp t ht)

#print axioms actualTimeStripStay_open
#print axioms exists_actualEquivariantTimeStripStay
end CannasHarness.Chapter28ActualEquivariantTimeStripStay
