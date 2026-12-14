import CannasHarness.Chapter17ActualKodairaThurstonSingularHurewiczDirection

/-! Genuine singular H₁ is ℤ³ for the original Kodaira–Thurston
quotient. Cycle injectivity follows by explicitly closing each actual
singular edge with affine-cover connector paths, whose additional
chains cancel on cycles. No Hodge comparison is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTSingularChainsModBoundaries (X : Type*) [TopologicalSpace X] :=
  KTSingularChain X 1 ⧸ (ktSingularBoundaryTwo X).range

def ktSingularChainClass (X : Type*) [TopologicalSpace X] :
    KTSingularChain X 1 →+ KTSingularChainsModBoundaries X :=
  QuotientAddGroup.mk' (ktSingularBoundaryTwo X).range

theorem ktSingularChainClass_killsBoundary {X : Type*} [TopologicalSpace X] (c : KTSingularChain X 2) :
    ktSingularChainClass X (ktSingularBoundaryTwo X c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨c,rfl⟩

def ktSingularHOneForget (X : Type*) [TopologicalSpace X] :
    KTLiteralSingularHOne X →+ KTSingularChainsModBoundaries X :=
  QuotientAddGroup.lift _ ((ktSingularChainClass X).comp (ktSingularBoundaryOne X).ker.subtype)
    (by rintro _ ⟨c,rfl⟩; exact ktSingularChainClass_killsBoundary c)

theorem ktSingularHOneForget_class {X : Type*} [TopologicalSpace X] (c : KTSingularCyclesOne X) :
    ktSingularHOneForget X (ktSingularHOneClass X c) = ktSingularChainClass X c := rfl

theorem ktSingularHOneForget_injective (X : Type*) [TopologicalSpace X] :
    Injective (ktSingularHOneForget X) := by
  have hker (a : KTLiteralSingularHOne X) (ha : ktSingularHOneForget X a = 0) : a = 0 := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (ktSingularBoundaryIntoCycles X).range a
    change ktSingularChainClass X c.1 = 0 at ha
    obtain ⟨d,hd⟩ := (QuotientAddGroup.eq_zero_iff c.1).mp ha
    exact (QuotientAddGroup.eq_zero_iff c).2 ⟨d,Subtype.ext hd⟩
  intro a b h
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,h,sub_self]

def ktSingularChainPathClass {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    KTSingularChainsModBoundaries X :=
  ktSingularChainClass X (FreeAbelianGroup.of (ktSingularPathEdge p))

theorem ktSingularChainPathClass_concat {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (r : Path y z) :
    ktSingularChainPathClass (p.trans r) = ktSingularChainPathClass p+ktSingularChainPathClass r := by
  have h := ktSingularChainClass_killsBoundary (FreeAbelianGroup.of (ktSingularConcatTriangle p r))
  rw [ktSingularConcat_is_actual_boundary,map_sub,map_add] at h
  exact (sub_eq_zero.mp h).symm

theorem ktSingularChainPathClass_reverse {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    ktSingularChainPathClass p.symm = -ktSingularChainPathClass p := by
  have h := ktSingularChainClass_killsBoundary (FreeAbelianGroup.of (ktSingularPathReversalTriangle p) +
    FreeAbelianGroup.of (ktSingularConstant 2 x))
  rw [ktSingularPathReversal_is_actual_boundary,map_add] at h
  change ktSingularChainPathClass p+ktSingularChainPathClass p.symm = 0 at h
  calc
    _ = ktSingularChainPathClass p+ktSingularChainPathClass p.symm-ktSingularChainPathClass p := by abel
    _ = _ := by rw [h,zero_sub]

def ktSingularConnectorChain (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    KTSingularChain ActualKTQuotient 0 →+ KTSingularChainsModBoundaries ActualKTQuotient :=
  FreeAbelianGroup.lift fun smp => ktSingularChainPathClass
    (ktSingularConnector s q (smp (ktSingularVertex 0 0)))

/-- The difference between winding followed by the true based-loop
construction and the original chain is exactly a linear function of
its zero-boundary. No generator assertion is assumed for cycles. -/
theorem ktSingularWindingClosure_on_every_chain (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    (ktSingularHOneForget ActualKTQuotient).comp
      ((ktSingularFromIntegralWinding s q).comp (ktSingularWindingOnChain s)) =
        ktSingularChainClass ActualKTQuotient -
          (ktSingularConnectorChain s q).comp (ktSingularBoundaryOne ActualKTQuotient) := by
  apply FreeAbelianGroup.lift_ext
  intro e
  let p := ktSingularEdgePath e
  change ktSingularHOneForget ActualKTQuotient
      (ktSingularFromIntegralWinding s q (ktSingularWindingOnChain s (FreeAbelianGroup.of e))) =
    ktSingularChainClass ActualKTQuotient (FreeAbelianGroup.of e) -
      ktSingularConnectorChain s q (ktSingularBoundaryOne ActualKTQuotient (FreeAbelianGroup.of e))
  have hw : ktSingularWindingOnChain s (FreeAbelianGroup.of e) =
        (deckReadout (ktNonbasedPathLabel s p)).toAdd := FreeAbelianGroup.lift_apply_of _ _
  rw [hw,← ktSingularClosePath_label s q p,ktSingularFromIntegralWinding_loop]
  change ktSingularChainPathClass (ktSingularClosePath s q p) =
    ktSingularChainClass ActualKTQuotient (FreeAbelianGroup.of e) -
      ktSingularConnectorChain s q (ktSingularBoundaryOne ActualKTQuotient (FreeAbelianGroup.of e))
  unfold ktSingularClosePath
  rw [ktSingularChainPathClass_concat,ktSingularChainPathClass_concat,ktSingularChainPathClass_reverse]
  have hc : ktSingularChainPathClass p = ktSingularChainClass ActualKTQuotient (FreeAbelianGroup.of e) := by
    change ktSingularChainClass ActualKTQuotient (FreeAbelianGroup.of (ktSingularPathEdge (ktSingularEdgePath e))) = _
    rw [ktSingularPathEdge_edgePath]
  rw [hc,ktSingularBoundaryOne_generator,map_sub]
  unfold ktSingularConnectorChain
  simp only [FreeAbelianGroup.lift_apply_of,ktSingularConstant,ContinuousMap.const_apply]
  abel

theorem ktSingularHOneWinding_right_inverse (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    RightInverse (ktSingularHOneWinding s) (ktSingularFromIntegralWinding s q) := by
  intro a
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
    (ktSingularBoundaryIntoCycles ActualKTQuotient).range a
  change ktSingularFromIntegralWinding s q
      (ktSingularHOneWinding s (ktSingularHOneClass ActualKTQuotient c)) =
        ktSingularHOneClass ActualKTQuotient c
  apply ktSingularHOneForget_injective ActualKTQuotient
  rw [ktSingularHOneWinding_cycleClass,ktSingularHOneForget_class]
  have h := DFunLike.congr_fun (ktSingularWindingClosure_on_every_chain s q) c.1
  change ktSingularHOneForget ActualKTQuotient
      (ktSingularFromIntegralWinding s q (ktSingularWindingOnChain s c.1)) =
      ktSingularChainClass ActualKTQuotient c.1 -
        ktSingularConnectorChain s q (ktSingularBoundaryOne ActualKTQuotient c.1) at h
  rw [show ktSingularBoundaryOne ActualKTQuotient c.1 = 0 from c.2,map_zero,sub_zero] at h
  exact h

def ktActualLiteralSingularHOneEquiv (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    KTLiteralSingularHOne ActualKTQuotient ≃+ Triple where
  toFun := ktSingularHOneWinding s
  invFun := ktSingularFromIntegralWinding s q
  left_inv := ktSingularHOneWinding_right_inverse s q
  right_inv := ktSingularHOneWinding_left_inverse s q
  map_add' := map_add _

theorem ktActualLiteralSingularHOne_rank_three :
    Module.finrank ℤ (KTLiteralSingularHOne ActualKTQuotient) = 3 := by
  let q := ktProjection (0 : Phase)
  let e : KTLiteralSingularHOne ActualKTQuotient ≃ₗ[ℤ] Triple :=
    (ktActualLiteralSingularHOneEquiv ktSingularCoverRepresentatives q).toIntLinearEquiv
  refine e.finrank_eq.trans ?_
  change Module.finrank ℤ (ℤ× (ℤ×ℤ)) = 3
  rw [Module.finrank_prod,Module.finrank_prod]
  norm_num [CommSemiring.finrank_self]

/-- The actual based-loop abelianization is identified with the
ordinary low-degree singular homology by the genuine loop edge. -/
def ktActualLoopAbelianizationToLiteralSingularHOne (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    Additive (Abelianization (KTActualBasedLoopGroup q)) ≃+ KTLiteralSingularHOne ActualKTQuotient :=
  (ktActualLoopAbelianizationAddEquiv (s.rep q) (s.projection q)).trans
    (ktActualLiteralSingularHOneEquiv s q).symm

theorem ktActualLoopAbelianizationToLiteralSingularHOne_loop (s : KTSingularRepresentatives)
    {q : ActualKTQuotient} (p : Path q q) :
    ktActualLoopAbelianizationToLiteralSingularHOne s q
      (Additive.ofMul (Abelianization.of (ktActualLoopClass p))) = ktSingularLoopCycleClass p := by
  change ktSingularFromIntegralWinding s q
    ((ktActualLoopAbelianization (s.rep q) (s.projection q)
      (Abelianization.of (ktActualLoopClass p))).toAdd) = _
  rw [ktActualLoopAbelianization_of,ktActualLoopIntegralReadout_class,
    ktSingularFromIntegralWinding_loop]

#print axioms ktSingularHOneForget_injective
#print axioms ktSingularWindingClosure_on_every_chain
#print axioms ktSingularHOneWinding_right_inverse
#print axioms ktActualLiteralSingularHOneEquiv
#print axioms ktActualLiteralSingularHOne_rank_three
#print axioms ktActualLoopAbelianizationToLiteralSingularHOne_loop

end CannasHarness.Ch17ActualKodairaThurston
