import CannasHarness.Chapter05BrownPrefixFreeNeighborhood
import CannasHarness.Chapter05PerturbationGlobalWindingTransfer

/-! The first Brown modification after an actual supported uncropping
has been constructed: support freeness preserves every fixed point
and every displacement winding; avoidance of the intermediate arcs
gives exact equality of all the required iterates. The geometric
existence of an uncropping homeomorphism is not assumed in any final
theorem about the original map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05BrownPrefixModificationConsequences
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05BrownPrefixFreeNeighborhood Ch05NativeWindingAndVariation Ch05OriginalLiftAllLoopWindingZero
  Ch05PerturbationGlobalWindingTransfer

theorem supported_free_precomposition_preserves_fixed_points
    (g A : Plane ≃ₜ Plane) (U : Set Plane) (hfree : Disjoint U (g '' U))
    (ha : ∀ x ∉ U, A x = x) (p : Plane) :
    g (A p) = p ↔ g p = p := by
  by_cases hp : p ∈ U
  · have hAp : A p ∈ U := by
      by_contra hx
      have he : A p = p := A.injective (ha (A p) hx)
      exact hx (he.symm ▸ hp)
    constructor
    · intro h
      exact False.elim (Set.disjoint_left.mp hfree hp ⟨A p,hAp,h⟩)
    · intro h
      exact False.elim (Set.disjoint_left.mp hfree hp ⟨p,hp,h⟩)
  · rw [ha p hp]

theorem supported_free_precomposition_preserves_plane_loop_variation
    (g : Plane ≃ₜ Plane) (A : I → Plane ≃ₜ Plane)
    (ha : Continuous (fun v : I × Plane => A v.1 v.2))
    (h₀ : ∀ x, A 0 x = x) (U : Set Plane) (hfree : Disjoint U (g '' U))
    (hU : ∀ t x, x ∉ U → A t x = x)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hN : ∀ s, g (L s) ≠ L s) :
    let f := (A 1).trans g
    ∀ (hF : ∀ s, f (L s) ≠ L s),
      angularVariation (planeLoopAngle g g.continuous L hN) =
      angularVariation (planeLoopAngle f f.continuous L hF) := by
  let f := (A 1).trans g
  change ∀ (hF : ∀ s, f (L s) ≠ L s),
      angularVariation (planeLoopAngle g g.continuous L hN) =
      angularVariation (planeLoopAngle f f.continuous L hF)
  intro hf
  let G : I × Plane → Plane := fun v => g (A v.1 v.2)
  have hG : Continuous G := g.continuous.comp ha
  have hG₀ (x : Plane) : G (0,x) = g x := congrArg g (h₀ x)
  have hN' (t s : I) : G (t,L s) ≠ L s := fun h => hN s
    ((supported_free_precomposition_preserves_fixed_points g (A t) U hfree (hU t) _).mp h)
  exact planeLoopVariation_equal_of_avoiding_family g f g.continuous f.continuous G hG
    hG₀ (fun _ => rfl) L hL hN' hN hf

private theorem agree_on_earlier_arc_outside_support
    {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (N : ℕ) (U : Set Plane) (hU : Disjoint U (previousOrbitArcs α N))
    (A : Plane ≃ₜ Plane) (ha : ∀ x ∉ U, A x = x) (i : ℕ) (hi : 1 ≤ i) (hiN : i < N) :
    EqOn (A.trans g) g (range (orbitArc g α i)) := by
  intro w hw
  have hprev : w ∈ previousOrbitArcs α N :=
    mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hiN⟩,hw⟩⟩
  have hn : w ∉ U := fun h => Set.disjoint_left.mp hU h hprev
  change g (A w) = g w
  rw [ha w hn]

/-- The exact intermediate image calculation for the first Brown
modification, conditional only on that actual supported uncropping
map. No free disk or supported map is invented here. -/
theorem first_modification_maps_exact_cropped_iterates
    {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) {s : I} (hs : α s = firstContactPoint F)
    (U : Set Plane) (hU : Disjoint U (previousOrbitArcs α F.iterate))
    (A : Plane ≃ₜ Plane) (ha : ∀ x ∉ U, A x = x)
    (hr : A '' range (initialCut F s hs) = range α) :
    let h : Plane ≃ₜ Plane := A.trans g
    ∀ i, 1 ≤ i → i ≤ F.iterate →
      (h : Plane → Plane)^[i] '' range (initialCut F s hs) = range (orbitArc g α i) := by
  let h : Plane ≃ₜ Plane := A.trans g
  let B := range (initialCut F s hs)
  change ∀ i, 1 ≤ i → i ≤ F.iterate →
    (h : Plane → Plane)^[i] '' B = range (orbitArc g α i)
  intro i
  induction i with
  | zero => intro hi; omega
  | succ j ih =>
    intro hj hjN
    cases j with
    | zero =>
      rw [Function.iterate_one, orbitArc_range, Function.iterate_one]
      change (g ∘ A) '' B = g '' range α
      rw [Set.image_comp, hr]
    | succ k =>
      have hk := ih (by omega) (by omega)
      have he := agree_on_earlier_arc_outside_support F.iterate U hU A ha (k + 1) (by omega) (by omega)
      calc
        _ = h '' ((h : Plane → Plane)^[k + 1] '' B) := by
          rw [Function.iterate_succ', Set.image_comp]
        _ = h '' range (orbitArc g α (k + 1)) := by rw [hk]
        _ = g '' range (orbitArc g α (k + 1)) := he.image_eq
        _ = _ := by
          rw [orbitArc_range g α (k + 1), orbitArc_range g α (k + 1 + 1),
            Function.iterate_succ' (g : Plane → Plane) (k + 1), Set.image_comp]

#print axioms supported_free_precomposition_preserves_fixed_points
#print axioms supported_free_precomposition_preserves_plane_loop_variation
#print axioms first_modification_maps_exact_cropped_iterates
end CannasHarness.Ch05BrownPrefixModificationConsequences
