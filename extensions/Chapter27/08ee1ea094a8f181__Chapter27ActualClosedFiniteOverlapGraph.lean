import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Filter Topology Relation
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack

/-- A finite CLOSED cover by nonempty pieces has a connected overlap
graph if the original ambient space is connected. The quotient label
has closed fibers and every subset of labels has closed preimage
because the union uses a FINITE subfamily. -/
theorem actual_closed_finite_cover_overlap_connected {M ι : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] [Finite ι]
    (W : ι → Set M) (hW : ∀ i, IsClosed (W i)) (hN : ∀ i, (W i).Nonempty)
    (hCov : ∀ x : M, ∃ i, x∈W i) :
    ∀ i j, EqvGen (fun i j => (W i∩W j).Nonempty) i j := by
  classical
  choose d hd using hCov
  let r (i j : ι) := (W i∩W j).Nonempty
  let Q : M → Quot r := fun x => Quot.mk r (d x)
  have ha (i : ι) (x : M) (hx : x∈W i) : Q x=Quot.mk r i :=
    Quot.sound ⟨x,hd x,hx⟩
  have hs (T : Set (Quot r)) : IsClosed (Q ⁻¹' T) := by
    have he : Q ⁻¹' T = ⋃ i : {i : ι // Quot.mk r i ∈ T}, W i.1 := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨⟨d x,hx⟩,hd x⟩
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        change Q x ∈ T
        rw [ha i.1 x hi]
        exact i.2
    rw [he]
    exact isClosed_iUnion_of_finite (fun i => hW i.1)
  have hLC : IsLocallyConstant Q := fun T => by
    have h := (hs Tᶜ).isOpen_compl
    simpa only [preimage_compl,compl_compl] using h
  intro i j
  obtain ⟨x,hx⟩ := hN i
  obtain ⟨y,hy⟩ := hN j
  have hQ := hLC.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)
  exact Quot.eqvGen_exact ((ha i x hx).symm.trans (hQ.trans (ha j y hy)))

/-- Directed layer-stack graph. Every edge raises the actual layer
number by exactly one, each vertex has at most one predecessor and
successor, and the undirected overlap relation connects all vertices.
Then every layer number has AT MOST one vertex. No finiteness
assumption beyond the natural-number height is needed for this
standalone combinatorial implication. -/
theorem actual_unbranched_layer_stack_height_injective {V : Type*} [Nonempty V]
    (height : V → ℕ) (R : V → V → Prop)
    (hRaise : ∀ ⦃x y⦄, R x y → height y=height x+1)
    (hOut : ∀ ⦃x y z⦄, R x y → R x z → y=z)
    (hIn : ∀ ⦃x y z⦄, R y x → R z x → y=z)
    (hConn : ∀ x y, EqvGen R x y) :
    Injective height := by
  classical
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have he : ∃ n : ℕ, ∃ v : V, height v=n := ⟨height v,v,rfl⟩
  obtain ⟨m,hm⟩ := Nat.find_spec he
  have hmin (x : V) : height m≤height x :=
    hm.symm ▸ Nat.find_min' he (show ∃ y : V, height y=height x from ⟨x,rfl⟩)
  have hBack {x y : V} (h : R y x) (hx : ReflTransGen R m x) : ReflTransGen R m y := by
    cases hx with
    | refl => exact False.elim (by have h' := hRaise h; have h'' := hmin y; omega)
    | tail path edge =>
      have hsame := hIn h edge
      exact hsame.symm ▸ path
  have hProp (x y : V) (h : EqvGen R x y) :
      ReflTransGen R m x ↔ ReflTransGen R m y := by
    induction h with
    | rel _ _ hxy => exact ⟨fun hx => hx.tail hxy,fun hy => hBack hxy hy⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hReach (x : V) : ReflTransGen R m x := (hProp m x (hConn m x)).mp ReflTransGen.refl
  have hMon (x : V) (hx : ReflTransGen R m x) : height m ≤ height x := by
    induction hx with
    | refl => exact le_rfl
    | tail _ e ih => rw [hRaise e]; omega
  have hCmp (x y : V) (hx : ReflTransGen R m x) (hy : ReflTransGen R m y)
      (hEq : height x=height y) : x=y := by
    induction hx generalizing y with
    | refl =>
      cases hy with
      | refl => rfl
      | tail p e =>
        have hM := hMon _ p
        have hE := hRaise e
        omega
    | tail px ex ih =>
      cases hy with
      | refl =>
        have hM := hMon _ px
        have hE := hRaise ex
        omega
      | tail py ey =>
        have hPrevEq : _ := ih _ py (by
          have hx' := hRaise ex
          have hy' := hRaise ey
          omega)
        cases hPrevEq
        exact hOut ex ey
  exact fun x y he => hCmp x y (hReach x) (hReach y) he

#print axioms actual_closed_finite_cover_overlap_connected
#print axioms actual_unbranched_layer_stack_height_injective
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
