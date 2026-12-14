import CannasHarness.Chapter17ActualKodairaThurstonSingularWindingTriangle
import CannasHarness.Chapter17ActualKodairaThurstonLoopAbelianization

/-! Genuine based loops give actual integral singular cycles under
the continuous Δ¹—I correspondence. The resulting map from Γ_ab
uses the accepted exact actual loop-group universal property. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

def ktSingularLoopCycle {q : ActualKTQuotient} (p : Path q q) :
    KTSingularCyclesOne ActualKTQuotient :=
  ⟨FreeAbelianGroup.of (ktSingularPathEdge p),by
    change ktSingularBoundaryOne ActualKTQuotient (FreeAbelianGroup.of (ktSingularPathEdge p)) = 0
    rw [ktSingularBoundaryOne_path,sub_self]⟩

def ktSingularLoopCycleClass {q : ActualKTQuotient} (p : Path q q) :
    KTLiteralSingularHOne ActualKTQuotient :=
  ktSingularHOneClass ActualKTQuotient (ktSingularLoopCycle p)

theorem ktSingularHOneClass_killsBoundary {X : Type*} [TopologicalSpace X] (c : KTSingularChain X 2) :
    ktSingularHOneClass X (ktSingularBoundaryIntoCycles X c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨c,rfl⟩

theorem ktSingularLoopCycleClass_concat {q : ActualKTQuotient} (p r : Path q q) :
    ktSingularLoopCycleClass (p.trans r) = ktSingularLoopCycleClass p+ktSingularLoopCycleClass r := by
  have h : ktSingularLoopCycle p + ktSingularLoopCycle r - ktSingularLoopCycle (p.trans r) =
      ktSingularBoundaryIntoCycles ActualKTQuotient (FreeAbelianGroup.of (ktSingularConcatTriangle p r)) := by
    apply Subtype.ext
    exact (ktSingularConcat_is_actual_boundary p r).symm
  have he := congrArg (ktSingularHOneClass ActualKTQuotient) h
  rw [map_sub,map_add,ktSingularHOneClass_killsBoundary] at he
  exact (sub_eq_zero.mp he).symm

theorem ktSingularLoopCycleClass_refl (q : ActualKTQuotient) :
    ktSingularLoopCycleClass (Path.refl q) = 0 := by
  have hp : ktSingularPathEdge (Path.refl q) = ktSingularConstant 1 q := by ext t; rfl
  have h : ktSingularLoopCycle (Path.refl q) = ktSingularBoundaryIntoCycles ActualKTQuotient
      (FreeAbelianGroup.of (ktSingularConstant 2 q)) := by
    apply Subtype.ext
    change FreeAbelianGroup.of (ktSingularPathEdge (Path.refl q)) =
      ktSingularBoundaryTwo ActualKTQuotient (FreeAbelianGroup.of (ktSingularConstant 2 q))
    rw [hp,ktSingularConstantEdge_is_actual_boundary]
  unfold ktSingularLoopCycleClass
  rw [h,ktSingularHOneClass_killsBoundary]

theorem ktSingularLoopCycleClass_of_fixedHomotopy {q : ActualKTQuotient} (p r : Path q q)
    (h : KTFixedEndpointHomotopy p r q q) :
    ktSingularLoopCycleClass p = ktSingularLoopCycleClass r := by
  obtain ⟨H,hc,hl,hr,hb,ht⟩ := h
  let H' : C(I×I,ActualKTQuotient) := ⟨H,hc⟩
  let K := FreeAbelianGroup.of (ktSingularSquareA H') - FreeAbelianGroup.of (ktSingularSquareB H') -
        FreeAbelianGroup.of (ktSingularConstant 2 q) + FreeAbelianGroup.of (ktSingularConstant 2 q)
  have he : ktSingularLoopCycle r - ktSingularLoopCycle p =
      ktSingularBoundaryIntoCycles ActualKTQuotient K := by
    apply Subtype.ext
    exact (ktSingularFixedEndpointSquare_is_actual_boundary p r H' hl hr hb ht).symm
  have ht := congrArg (ktSingularHOneClass ActualKTQuotient) he
  rw [map_sub,ktSingularHOneClass_killsBoundary] at ht
  exact (sub_eq_zero.mp ht).symm

def ktSingularHurewicz (q : ActualKTQuotient) :
    KTActualBasedLoopGroup q →* Multiplicative (KTLiteralSingularHOne ActualKTQuotient) where
  toFun := Quotient.lift (fun p : Path q q => Multiplicative.ofAdd (ktSingularLoopCycleClass p))
    (fun p r h => congrArg Multiplicative.ofAdd (ktSingularLoopCycleClass_of_fixedHomotopy p r h))
  map_one' := by
    change Multiplicative.ofAdd (ktSingularLoopCycleClass (Path.refl q)) = 1
    rw [ktSingularLoopCycleClass_refl]
    rfl
  map_mul' := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ p r =>
      change Multiplicative.ofAdd (ktSingularLoopCycleClass (p.trans r)) =
        Multiplicative.ofAdd (ktSingularLoopCycleClass p + ktSingularLoopCycleClass r)
      rw [ktSingularLoopCycleClass_concat]

theorem ktSingularHurewicz_class {q : ActualKTQuotient} (p : Path q q) :
    (ktSingularHurewicz q (ktActualLoopClass p)).toAdd = ktSingularLoopCycleClass p := rfl

def ktSingularFromIntegralWindingMult (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    MultiplicativeTriple →* Multiplicative (KTLiteralSingularHOne ActualKTQuotient) :=
  Classical.choose (ktActualLoopAbelianization_universal (s.rep q) (s.projection q) (ktSingularHurewicz q))

theorem ktSingularFromIntegralWinding_comp (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    (ktSingularFromIntegralWindingMult s q).comp (ktActualLoopIntegralReadout (s.rep q) (s.projection q)) =
      ktSingularHurewicz q :=
  (Classical.choose_spec
    (ktActualLoopAbelianization_universal (s.rep q) (s.projection q) (ktSingularHurewicz q))).1

def ktSingularFromIntegralWinding (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    Triple →+ KTLiteralSingularHOne ActualKTQuotient where
  toFun k := (ktSingularFromIntegralWindingMult s q (Multiplicative.ofAdd k)).toAdd
  map_zero' := by
    change (ktSingularFromIntegralWindingMult s q 1).toAdd = 0
    rw [map_one]
    rfl
  map_add' x y := by
    change (ktSingularFromIntegralWindingMult s q
      (Multiplicative.ofAdd x * Multiplicative.ofAdd y)).toAdd = _
    rw [map_mul]
    rfl

theorem ktSingularFromIntegralWinding_loop (s : KTSingularRepresentatives) {q : ActualKTQuotient}
    (p : Path q q) :
    ktSingularFromIntegralWinding s q
      (deckReadout (ktBasedLoopLabel (s.rep q) (s.projection q) p)).toAdd =
        ktSingularLoopCycleClass p := by
  have h := DFunLike.congr_fun (ktSingularFromIntegralWinding_comp s q) (ktActualLoopClass p)
  change ktSingularFromIntegralWindingMult s q
      (ktActualLoopIntegralReadout (s.rep q) (s.projection q) (ktActualLoopClass p)) =
        ktSingularHurewicz q (ktActualLoopClass p) at h
  rw [ktActualLoopIntegralReadout_class] at h
  exact congrArg Multiplicative.toAdd h

theorem ktSingularHOneWinding_cycleClass (s : KTSingularRepresentatives)
    (c : KTSingularCyclesOne ActualKTQuotient) :
    ktSingularHOneWinding s (ktSingularHOneClass ActualKTQuotient c) = ktSingularWindingOnChain s c := rfl

theorem ktSingularHOneWinding_loop (s : KTSingularRepresentatives) {q : ActualKTQuotient} (p : Path q q) :
    ktSingularHOneWinding s (ktSingularLoopCycleClass p) =
      (deckReadout (ktBasedLoopLabel (s.rep q) (s.projection q) p)).toAdd := by
  unfold ktSingularLoopCycleClass
  rw [ktSingularHOneWinding_cycleClass]
  change ktSingularWindingOnChain s (FreeAbelianGroup.of (ktSingularPathEdge p)) = _
  unfold ktSingularWindingOnChain
  rw [FreeAbelianGroup.lift_apply_of]
  unfold ktSingularWindingOnEdge
  have h := ktNonbasedPathLabel_same_trace s (ktSingularEdgePath (ktSingularPathEdge p)) p (by
    intro t
    change p (ktSingularEdgeClock (ktSingularEdgeParam t)) = p t
    rw [ktSingularEdgeClock_stdEquiv]
    exact congrArg p ((stdSimplexEquivIcc ℝ).apply_symm_apply t))
  rw [h,ktNonbasedPathLabel_loop]

theorem ktSingularHOneWinding_left_inverse (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    LeftInverse (ktSingularHOneWinding s) (ktSingularFromIntegralWinding s q) := by
  intro a
  obtain ⟨b,hb⟩ := ktActualLoopIntegralReadout_surjective (s.rep q) (s.projection q) (Multiplicative.ofAdd a)
  induction b using Quotient.inductionOn with
  | _ p =>
    change ktActualLoopIntegralReadout (s.rep q) (s.projection q) (ktActualLoopClass p) = _ at hb
    rw [ktActualLoopIntegralReadout_class] at hb
    have h : (deckReadout (ktBasedLoopLabel (s.rep q) (s.projection q) p)).toAdd = a :=
      congrArg Multiplicative.toAdd hb
    rw [← h,ktSingularFromIntegralWinding_loop,ktSingularHOneWinding_loop]

#print axioms ktSingularLoopCycleClass_of_fixedHomotopy
#print axioms ktSingularHurewicz
#print axioms ktSingularFromIntegralWinding_loop
#print axioms ktSingularHOneWinding_loop
#print axioms ktSingularHOneWinding_left_inverse

end CannasHarness.Ch17ActualKodairaThurston
