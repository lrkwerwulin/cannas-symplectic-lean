import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic

/-! Cannas da Silva §24.5, frozen p.158:b004: shrink near a point so that
only a prescribed neighborhood of its stabilizer can move two nearby
points into one another. This is a topological compactness argument. -/

set_option autoImplicit false
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

section CompactTransporter

variable {G X : Type*} [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X]

/-- The transporter relation for a closed set of group parameters is
closed on (X\times X). This needs continuity and compact parameter
space, not a smooth structure or an assumed slice. -/
theorem isClosed_transporter_of_isClosed
    (act : G × X → X) (hact : Continuous act) (C : Set G) (hC : IsClosed C) :
    IsClosed {z : X × X | ∃ g ∈ C, act (g,z.1) = z.2} := by
  let R : Set (G × (X × X)) :=
    {q | q.1 ∈ C ∧ act (q.1,q.2.1) = q.2.2}
  have hR : IsClosed R :=
    (hC.preimage continuous_fst).inter
      (isClosed_eq (hact.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd)
  have hEq : Prod.snd '' R = {z : X × X | ∃ g ∈ C, act (g,z.1) = z.2} := by
    ext z
    constructor
    · rintro ⟨⟨g,z'⟩,⟨hg,he⟩,rfl⟩
      exact ⟨g,hg,he⟩
    · rintro ⟨g,hg,he⟩
      exact ⟨(g,z),⟨hg,he⟩,rfl⟩
  rw [← hEq]
  exact isClosedMap_snd_of_compactSpace _ hR

/-- For every open neighborhood (U) of the actual stabilizer at (p),
there is a single open neighborhood (V) of (p) with
`g • x = y` and `x,y ∈ V` implying `g ∈ U`. -/
theorem exists_open_transporter_subset
    (act : G × X → X) (hact : Continuous act) (p : X)
    (U : Set G) (hU : IsOpen U) (hpU : ∀ g, act (g,p) = p → g ∈ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ g x y, x ∈ V → y ∈ V → act (g,x) = y → g ∈ U := by
  let R := {z : X × X | ∃ g ∈ Uᶜ, act (g,z.1) = z.2}
  have hR : IsClosed R := isClosed_transporter_of_isClosed act hact Uᶜ hU.isClosed_compl
  have hpR : (p,p) ∈ Rᶜ := fun ⟨g,hg,he⟩ ↦ hg (hpU g he)
  have hN := hR.isOpen_compl.mem_nhds hpR
  rw [nhds_prod_eq] at hN
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hN
  obtain ⟨A',hA's,hA'o,hpA'⟩ := mem_nhds_iff.mp hA
  obtain ⟨B',hB's,hB'o,hpB'⟩ := mem_nhds_iff.mp hB
  refine ⟨A' ∩ B',hA'o.inter hB'o,⟨hpA',hpB'⟩,?_⟩
  intro g x y hx hy hxy
  by_contra hg
  exact hAB (show (x,y) ∈ A ×ˢ B from ⟨hA's hx.1,hB's hy.2⟩) ⟨g,hg,hxy⟩

end CompactTransporter

section OrbitIdentification

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- A finite stabilizer admits a single invariant open core inside
each prescribed open neighborhood of its fixed point. -/
theorem exists_open_invariant_core [ContinuousConstSMul G X]
    (p : X) [Finite ↥(MulAction.stabilizer G p)]
    (U : Set X) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∀ h : MulAction.stabilizer G p, MapsTo ((h : G) • ·) V V := by
  let H := MulAction.stabilizer G p
  let V : Set X := ⋂ h : H, ((h : G) • ·) ⁻¹' U
  have hV : IsOpen V :=
    isOpen_iInter_of_finite fun h : H ↦ hU.preimage (continuous_const_smul (h : G))
  have hpV : p ∈ V := by
    apply mem_iInter.mpr
    intro h
    change (h : G) • p ∈ U
    rw [show (h : G) • p = p from h.property]
    exact hpU
  have hVU : V ⊆ U := by
    intro x hx
    have ht := mem_iInter.mp hx (1 : H)
    change ((1 : H) : G) • x ∈ U at ht
    simpa only [Subgroup.coe_one, one_smul] using ht
  refine ⟨V,hV,hpV,hVU,?_⟩
  intro h x hx
  apply mem_iInter.mpr
  intro k
  have he := mem_iInter.mp hx (k*h)
  change (k : G) • ((h : G) • x) ∈ U
  rwa [← mul_smul]

/-- Upgrade local uniqueness near the identity to exact finite-isotropy
identifications on a smaller invariant slice. The only additional
geometric input is the no-small-motion property; no quotient or
saturated neighborhood is assumed. -/
theorem exists_invariant_transporter_shrink
    [ContinuousSMul G X] (p : X) [Finite ↥(MulAction.stabilizer G p)]
    (S : Set X)
    (hInv : ∀ h : MulAction.stabilizer G p, MapsTo ((h : G) • ·) S S)
    (N : Set G) (hN : IsOpen N) (h1 : (1 : G) ∈ N)
    (hLocal : ∀ g ∈ N, ∀ x ∈ S, ∀ y ∈ S, g • x = y → g = 1) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      (∀ h : MulAction.stabilizer G p, MapsTo ((h : G) • ·) V V) ∧
      ∀ g x y, x ∈ S ∩ V → y ∈ S ∩ V → g • x = y → g ∈ MulAction.stabilizer G p := by
  let H := MulAction.stabilizer G p
  let U : Set G := ⋃ h : H, (fun g : G ↦ g * (h : G)) '' N
  have hU : IsOpen U :=
    isOpen_iUnion fun h : H ↦ (isOpenMap_mul_right (h : G)) _ hN
  have hHU : ∀ g : G, g • p = p → g ∈ U := by
    intro g hg
    exact mem_iUnion.mpr ⟨⟨g,hg⟩,1,h1,one_mul g⟩
  obtain ⟨V₀,hV₀,hpV₀,hT⟩ := exists_open_transporter_subset
    (fun q : G × X ↦ q.1 • q.2) (continuous_fst.smul continuous_snd) p U hU hHU
  obtain ⟨V,hV,hpV,hVV₀,hVInv⟩ := exists_open_invariant_core (G := G) p V₀ hV₀ hpV₀
  refine ⟨V,hV,hpV,hVInv,?_⟩
  intro g x y hx hy hxy
  have hg := hT g x y (hVV₀ hx.2) (hVV₀ hy.2) hxy
  obtain ⟨h,n,hn,he⟩ := mem_iUnion.mp hg
  change n * (h : G) = g at he
  have hn1 : n = 1 := hLocal n hn ((h : G) • x) (hInv h hx.1) y hy.1 (by
    rw [← mul_smul,he]
    exact hxy)
  rw [← he,hn1,one_mul]
  exact h.property

end OrbitIdentification
end CannasHarness.Smooth.Ch24FiniteSlice
