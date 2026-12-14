import CannasHarness.Chapter17ActualKodairaThurstonLiteralIntegerCochains
import CannasHarness.Chapter17ActualKodairaThurstonSingularIntegralPeriodLattice

/-! The genuine degree-one integer coefficient map has exactly the
previous integral-period subgroup as image. Surjectivity onto it is
checked on literal integer basis cycles; injectivity uses the
integer all-chain connector relation, not a rank comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 23000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktActualIntegerCohomologyToReal_evaluation (b : KTActualIntegerCocycles ActualKTQuotient)
    (c : KTSingularCyclesOne ActualKTQuotient) :
    ktActualIntegralCycleEvaluation c
      (ktActualIntegerCohomologyToReal ActualKTQuotient (ktIntegerSingularCocycleClass ActualKTQuotient b)) =
        (b.1 c.1 : ℝ) := by
  rw [ktActualIntegerCohomologyToReal_class,ktActualIntegralCycleEvaluation_class]
  exact ktIntegerSingularCochainToReal_on_integer_chain ActualKTQuotient b.1 c.1

/-- Equality on the three actual integer loop cycles determines the
real singular class via the previously proved comparison of classes. -/
theorem ktActualRealSingularCohomologyOne_ext_basis (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (a b : KTActualRealSingularHOne ActualKTQuotient)
    (h : ∀ i : Fin 3, ktActualIntegralCycleEvaluation (ktActualPeriodBasisCycle s q i) a =
      ktActualIntegralCycleEvaluation (ktActualPeriodBasisCycle s q i) b) : a = b := by
  obtain ⟨u,rfl⟩ := (ktActualChartwiseSingularPeriodEquiv s).surjective a
  obtain ⟨v,rfl⟩ := (ktActualChartwiseSingularPeriodEquiv s).surjective b
  apply congrArg (ktActualChartwiseSingularPeriodEquiv s)
  apply ktActualChartwiseHOneRealTriple.injective
  simp only [ktActualIntegralCycleEvaluation_periodComparison,ktActualChartwiseIntegerCyclePeriod_basis] at h
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

def ktActualIntegerWindingDot (n : Triple) : Triple →+ ℤ where
  toFun m := n.1*m.1 + n.2.1*m.2.1 + n.2.2*m.2.2
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add]
    ring

theorem ktActualIntegerWindingDot_basis (n : Triple) (i : Fin 3) :
    ktActualIntegerWindingDot n (ktSingularIntBasis i) = ktSingularIntCoord n i := by
  fin_cases i <;> norm_num [ktActualIntegerWindingDot,ktSingularIntBasis,ktSingularIntCoord]

def ktActualIntegerWindingCocycle (s : KTSingularRepresentatives) (n : Triple) :
    KTActualIntegerCocycles ActualKTQuotient :=
  ⟨(ktActualIntegerWindingDot n).comp (ktSingularWindingOnChain s),by
    apply AddMonoidHom.ext
    intro c
    change ktActualIntegerWindingDot n
      (ktSingularWindingOnChain s (ktSingularBoundaryTwo ActualKTQuotient c)) = 0
    have h := DFunLike.congr_fun (ktSingularWinding_kills_actual_boundary s) c
    change ktSingularWindingOnChain s (ktSingularBoundaryTwo ActualKTQuotient c) = 0 at h
    rw [h,map_zero]⟩

theorem ktActualIntegerWindingCocycle_basis (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (n : Triple) (i : Fin 3) :
    (ktActualIntegerWindingCocycle s n).1 (ktActualPeriodBasisCycle s q i).1 = ktSingularIntCoord n i := by
  change ktActualIntegerWindingDot n (ktActualLiteralSingularHOneEquiv s q
    (ktSingularHOneClass ActualKTQuotient (ktActualPeriodBasisCycle s q i))) = _
  rw [ktActualPeriodBasisCycle_winding,ktActualIntegerWindingDot_basis]

theorem ktActualIntegerWindingCocycle_coefficientClass (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (n : Triple) :
    ktActualIntegerCohomologyToReal ActualKTQuotient
      (ktIntegerSingularCocycleClass ActualKTQuotient (ktActualIntegerWindingCocycle s n)) =
        ktActualSingularIntegralPeriodEmbedding s n := by
  apply ktActualRealSingularCohomologyOne_ext_basis s q
  intro i
  rw [ktActualIntegerCohomologyToReal_evaluation,ktActualIntegerWindingCocycle_basis]
  change (ktSingularIntCoord n i : ℝ) = ktActualIntegralCycleEvaluation (ktActualPeriodBasisCycle s q i)
    (ktActualChartwiseSingularPeriodEquiv s (ktActualIntegralPeriodEmbedding n))
  rw [ktActualIntegralCycleEvaluation_periodComparison,ktActualChartwiseIntegerCyclePeriod_basis]
  unfold ktActualChartwisePeriodCoordinate
  rw [ktActualIntegralPeriodEmbedding_weights]
  fin_cases i <;> rfl

theorem ktActualIntegerCohomologyToReal_range (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    (ktActualIntegerCohomologyToReal ActualKTQuotient).range = ktActualSingularIntegralPeriodLattice s := by
  apply SetLike.ext
  intro a
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨b,rfl⟩ := ktIntegerSingularCocycleClass_surjective ActualKTQuotient u
    apply (ktActualSingularIntegralPeriodLattice_iff_all_cycles s q _).2
    intro c
    exact ⟨b.1 c.1,ktActualIntegerCohomologyToReal_evaluation b c⟩
  · rintro ⟨n,rfl⟩
    exact ⟨ktIntegerSingularCocycleClass ActualKTQuotient (ktActualIntegerWindingCocycle s n),
      ktActualIntegerWindingCocycle_coefficientClass s q n⟩

def ktActualIntegerCocycleChainQuotientLift (b : KTActualIntegerCocycles ActualKTQuotient) :
    KTSingularChainsModBoundaries ActualKTQuotient →+ ℤ :=
  QuotientAddGroup.lift (ktSingularBoundaryTwo ActualKTQuotient).range b.1 (by
    rintro _ ⟨c,rfl⟩
    exact DFunLike.congr_fun b.2 c)

theorem ktActualIntegerCocycleChainQuotientLift_class (b : KTActualIntegerCocycles ActualKTQuotient)
    (c : KTSingularChain ActualKTQuotient 1) :
    ktActualIntegerCocycleChainQuotientLift b (ktSingularChainClass ActualKTQuotient c) = b.1 c := rfl

theorem ktActualIntegerCocycle_coboundary_of_zero_on_cycles (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (b : KTActualIntegerCocycles ActualKTQuotient)
    (h : ∀ c : KTSingularCyclesOne ActualKTQuotient, b.1 c.1 = 0) :
    ∃ a : KTActualIntegerCochain ActualKTQuotient 0, ktIntegerSingularCoboundaryIntoCocycles ActualKTQuotient a = b := by
  let φ := ktActualIntegerCocycleChainQuotientLift b
  have hz (z : KTLiteralSingularHOne ActualKTQuotient) :
      φ (ktSingularHOneForget ActualKTQuotient z) = 0 := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (ktSingularBoundaryIntoCycles ActualKTQuotient).range z
    exact h c
  refine ⟨φ.comp (ktSingularConnectorChain s q),?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro c
  have hc := congrArg φ (DFunLike.congr_fun (ktSingularWindingClosure_on_every_chain s q) c)
  change φ (ktSingularHOneForget ActualKTQuotient
      (ktSingularFromIntegralWinding s q (ktSingularWindingOnChain s c))) =
    φ (ktSingularChainClass ActualKTQuotient c -
      ktSingularConnectorChain s q (ktSingularBoundaryOne ActualKTQuotient c)) at hc
  rw [hz,map_sub] at hc
  have h' : b.1 c - φ (ktSingularConnectorChain s q (ktSingularBoundaryOne ActualKTQuotient c)) = 0 :=
    hc.symm
  exact (sub_eq_zero.mp h').symm

theorem ktActualIntegerCohomologyToReal_injective (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    Injective (ktActualIntegerCohomologyToReal ActualKTQuotient) := by
  let F := ktActualIntegerCohomologyToReal ActualKTQuotient
  have hk (a : KTActualIntegerSingularCohomologyOne ActualKTQuotient) (h : F a = 0) : a = 0 := by
    obtain ⟨b,rfl⟩ := ktIntegerSingularCocycleClass_surjective ActualKTQuotient a
    have h0 (c : KTSingularCyclesOne ActualKTQuotient) : b.1 c.1 = 0 := by
      have hc := congrArg (ktActualIntegralCycleEvaluation c) h
      change ktActualIntegralCycleEvaluation c (ktActualIntegerCohomologyToReal ActualKTQuotient
        (ktIntegerSingularCocycleClass ActualKTQuotient b)) = ktActualIntegralCycleEvaluation c 0 at hc
      rw [ktActualIntegerCohomologyToReal_evaluation,map_zero] at hc
      exact_mod_cast hc
    obtain ⟨u,hu⟩ := ktActualIntegerCocycle_coboundary_of_zero_on_cycles s q b h0
    rw [← hu]
    exact ktIntegerSingularCocycleClass_killsCoboundary ActualKTQuotient u
  intro a b hab
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub,hab,sub_self]

def ktActualIntegerCohomologyEquivIntegralPeriodLattice (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    KTActualIntegerSingularCohomologyOne ActualKTQuotient ≃+ ↥(ktActualSingularIntegralPeriodLattice s) :=
  AddEquiv.ofBijective ((ktActualIntegerCohomologyToReal ActualKTQuotient).codRestrict
    (ktActualSingularIntegralPeriodLattice s) (fun a => by
      rw [← ktActualIntegerCohomologyToReal_range s q]
      exact ⟨a,rfl⟩)) ⟨fun _ _ h =>
        ktActualIntegerCohomologyToReal_injective s q (congrArg Subtype.val h),
      fun b => by
        have hb : b.1 ∈ (ktActualIntegerCohomologyToReal ActualKTQuotient).range := by
          rw [ktActualIntegerCohomologyToReal_range s q]
          exact b.2
        obtain ⟨a,ha⟩ := hb
        exact ⟨a,Subtype.ext ha⟩⟩

theorem ktActualIntegerCohomologyEquivIntegralPeriodLattice_apply
    (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (a : KTActualIntegerSingularCohomologyOne ActualKTQuotient) :
    (ktActualIntegerCohomologyEquivIntegralPeriodLattice s q a).1 =
      ktActualIntegerCohomologyToReal ActualKTQuotient a := rfl

#print axioms ktActualIntegerCohomologyToReal_evaluation
#print axioms ktActualRealSingularCohomologyOne_ext_basis
#print axioms ktActualIntegerWindingCocycle_basis
#print axioms ktActualIntegerWindingCocycle_coefficientClass
#print axioms ktActualIntegerCohomologyToReal_range
#print axioms ktActualIntegerCocycle_coboundary_of_zero_on_cycles
#print axioms ktActualIntegerCohomologyToReal_injective
#print axioms ktActualIntegerCohomologyEquivIntegralPeriodLattice_apply

end CannasHarness.Ch17ActualKodairaThurston
