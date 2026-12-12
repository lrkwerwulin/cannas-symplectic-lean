import CannasHarness.Chapter05NativeFirstContactJordanLoop

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
open CannasHarness.Ch05LiteralStripPlaneExtension CannasHarness.Ch05NativeTranslationArcAtPeriodicPoint
  CannasHarness.Ch05FirstContactTranslationArc CannasHarness.Ch05NativeFirstContactJordanLoop
  CannasHarness.Ch05SimpleLoopCircleEmbedding CannasHarness.Ch05IteratedTranslationArcIncidence
namespace CannasHarness.Ch05NativeJordanRAW

theorem actual_periodic_center_forces_embedded_circle_without_fixed_points
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) {n : ℕ} (hn : 1 < n) (hper : (g : Plane → Plane)^[n] m = m) :
    ∃ q : Plane, ∃ L : Path q q, InjOn L (Iio (1 : I)) ∧
      (∀ w ∈ range L, g w ≠ w) ∧
      ∃ J : C(Circle, Plane), IsClosedEmbedding J ∧ range J = range L :=
  (first_contact_from_actual_periodic_point g α hα.2.1 hn hper).elim
    (actual_translation_arc_first_return_gives_jordan_curve hα)

theorem two_cycle_exact_original_two_arms
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) = p) :
    ∃ J : C(Circle, Plane), IsClosedEmbedding J ∧ range J = range α ∪ g '' range α := by
  let Q : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
  obtain ⟨hL, hR⟩ := two_cycle_simple_jordan_loop hα h2
  obtain ⟨J, hJ, hJr⟩ := simple_loop_has_actual_jordan_curve (α.trans Q) hL
  exact ⟨J, hJ, hJr.trans hR⟩

#print axioms actual_periodic_center_forces_embedded_circle_without_fixed_points
#print axioms two_cycle_exact_original_two_arms
end CannasHarness.Ch05NativeJordanRAW
