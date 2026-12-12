import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-! Compactness excludes transporters away from the actual
stabilizer. The invariant core is the literal finite intersection
of all translates, not a metric or freeness assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

section CompactTransporter
variable {G X M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M]

/-- For two actual nearby slice points, any group element relating
them lies in a right translate of the specified neighborhood of 1
by an actual element of the stabilizer at the center. -/
theorem actual_compact_slice_transporter_near_real_stabilizer
    (s : X→M) (hs : Continuous s) (z : X)
    (H : Subgroup G) (hH : H=MulAction.stabilizer G (s z))
    (V : Set G) (hV : IsOpen V) (h1 : (1:G)∈V) :
    ∃ W : Set X, IsOpen W ∧ z∈W ∧
      ∀ g : G, ∀ x∈W, ∀ y∈W, g • s x=s y →
        ∃ a : H,g*(a.val)⁻¹∈V := by
  let U : Set G := ⋃ a : H, (fun g : G => g*(a.val)⁻¹) ⁻¹' V
  have hU : IsOpen U := isOpen_iUnion fun a =>
    hV.preimage (continuous_id.mul continuous_const)
  have hHU : (H:Set G)⊆U := by
    intro a ha
    refine mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    change a*a⁻¹∈V
    simpa using h1
  let B : Set (G×(X×X)) := {v | v.1∈Uᶜ ∧ v.1 • s v.2.1=s v.2.2}
  have hLeft : Continuous (fun v : G×(X×X) => v.1 • s v.2.1) :=
    continuous_fst.smul (hs.comp (continuous_fst.comp continuous_snd))
  have hRight : Continuous (fun v : G×(X×X) => s v.2.2) :=
    hs.comp (continuous_snd.comp continuous_snd)
  have hB : IsClosed B :=
    (hU.isClosed_compl.preimage continuous_fst).inter (isClosed_eq hLeft hRight)
  let C : Set (X×X) := Prod.snd '' B
  have hC : IsClosed C := isClosedMap_snd_of_compactSpace _ hB
  have hz : (z,z)∈Cᶜ := by
    rintro ⟨⟨a,x,y⟩,haB,he⟩
    cases he
    have ha : a∈H := by
      rw [hH]
      exact haB.2
    exact haB.1 (hHU ha)
  obtain ⟨W₁,W₂,hW₁,hz₁,hW₂,hz₂,hsub⟩ := mem_nhds_prod_iff'.mp (hC.isOpen_compl.mem_nhds hz)
  refine ⟨W₁∩W₂,hW₁.inter hW₂,⟨hz₁,hz₂⟩,?_⟩
  intro g x hx y hy he
  have hgu : g∈U := by
    by_contra hbad
    exact hsub ⟨hx.1,hy.2⟩ ⟨(g,x,y),⟨hbad,he⟩,rfl⟩
  exact mem_iUnion.mp hgu
end CompactTransporter

section FiniteCore
variable {H X : Type*} [Group H] [MulAction H X]

/-- The actual all-translates core. -/
def actualFiniteSliceCore (W : Set X) : Set X := {x : X | ∀ a : H,a•x∈W}

theorem actualFiniteSliceCore_subset (W : Set X) : actualFiniteSliceCore (H:=H) W⊆W := by
  intro x hx
  have h := hx 1
  simpa only [one_smul] using h

theorem actualFiniteSliceCore_fixed_mem (W : Set X) (z : X)
    (hz : z∈W) (hFix : ∀ a : H,a•z=z) :
    z∈actualFiniteSliceCore (H:=H) W := fun a => (hFix a).symm ▸ hz

theorem actualFiniteSliceCore_invariant (W : Set X) (a : H) (x : X) :
    a•x∈actualFiniteSliceCore (H:=H) W ↔ x∈actualFiniteSliceCore (H:=H) W := by
  constructor
  · intro h b
    have hb := h (b*a⁻¹)
    simpa only [←mul_smul,inv_mul_cancel_right] using hb
  · intro h b
    exact (mul_smul b a x) ▸ h (b*a)

variable [TopologicalSpace X]

theorem actualFiniteSliceCore_isOpen [Finite H] [ContinuousConstSMul H X] (W : Set X) (hW : IsOpen W) :
    IsOpen (actualFiniteSliceCore (H:=H) W) := by
  have h : actualFiniteSliceCore (H:=H) W=⋂ a : H,(fun x:X=>a•x)⁻¹' W := by
    ext x
    simp only [actualFiniteSliceCore,mem_setOf_eq,mem_iInter,mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite (fun a => hW.preimage (continuous_const_smul a))
end FiniteCore

#print axioms actual_compact_slice_transporter_near_real_stabilizer
#print axioms actualFiniteSliceCore_subset
#print axioms actualFiniteSliceCore_fixed_mem
#print axioms actualFiniteSliceCore_invariant
#print axioms actualFiniteSliceCore_isOpen
end CannasHarness.Smooth.Ch30FiniteCoverVolume
