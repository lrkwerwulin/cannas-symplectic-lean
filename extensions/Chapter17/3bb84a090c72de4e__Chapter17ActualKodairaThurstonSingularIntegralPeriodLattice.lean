import CannasHarness.Chapter17ActualKodairaThurstonChartwiseIntegralPeriodLattice
import CannasHarness.Chapter17ActualKodairaThurstonSingularPeriodComparison

/-! Integral periods in the actual real cochain quotient, evaluated on
literal integer cycles via actual coefficient extension. On each edge
the comparison uses its true deck displacement and endpoint correction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 22000

noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktActualIntegralCycleEvaluationOnCocycle (c : KTSingularCyclesOne ActualKTQuotient) :
    KTActualRealCocycles ActualKTQuotient →ₗ[ℝ] ℝ where
  toFun b := b.1 (ktSingularChainToCoeff ℝ ActualKTQuotient 1 c.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ktActualIntegralCycleEvaluation (c : KTSingularCyclesOne ActualKTQuotient) :
    KTActualRealSingularHOne ActualKTQuotient →ₗ[ℝ] ℝ :=
  @ktCoeffModuleQuotientLift ℝ (↥(KTActualRealCocycles ActualKTQuotient)) inferInstance
    (KTActualRealCocycles ActualKTQuotient).addCommGroup
    (KTActualRealCocycles ActualKTQuotient).module
    (ktRealSingularCoboundaryIntoCocycles ActualKTQuotient).range ℝ inferInstance inferInstance
    (ktActualIntegralCycleEvaluationOnCocycle c) (by
      rintro _ ⟨b,rfl⟩
      change b (ktSingularCoeffDOne ℝ ActualKTQuotient
        (ktSingularChainToCoeff ℝ ActualKTQuotient 1 c.1)) = 0
      rw [ktSingularCoeffDOne_commutes_with_integral,
        show ktSingularBoundaryOne ActualKTQuotient c.1 = 0 from c.2,map_zero,map_zero])

theorem ktActualIntegralCycleEvaluation_class (c : KTSingularCyclesOne ActualKTQuotient)
    (b : KTActualRealCocycles ActualKTQuotient) :
    ktActualIntegralCycleEvaluation c (ktRealSingularCocycleClass ActualKTQuotient b) =
      b.1 (ktSingularChainToCoeff ℝ ActualKTQuotient 1 c.1) := rfl

theorem ktActualIntegralCycleEvaluation_kills_integralBoundary (b : KTActualRealCocycles ActualKTQuotient)
    (c : KTSingularChain ActualKTQuotient 2) :
    ktActualIntegralCycleEvaluation (ktSingularBoundaryIntoCycles ActualKTQuotient c)
      (ktRealSingularCocycleClass ActualKTQuotient b) = 0 := by
  rw [ktActualIntegralCycleEvaluation_class]
  change b.1 (ktSingularChainToCoeff ℝ ActualKTQuotient 1
    (ktSingularBoundaryTwo ActualKTQuotient c)) = 0
  rw [← ktSingularCoeffDTwo_commutes_with_integral]
  exact DFunLike.congr_fun b.2 (ktSingularChainToCoeff ℝ ActualKTQuotient 2 c)

private def ktIntegerWindingWeight (w : KTFormWeights) : Triple →+ ℝ where
  toFun m := ktFormPairing w (ktIntegralTripleCast m)
  map_zero' := by simp [ktFormPairing,ktIntegralTripleCast]
  map_add' a b := by
    simp only [ktFormPairing,ktIntegralTripleCast,Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

private def ktActualIntegerPeriodBasepointCochain (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) : KTSingularChain ActualKTQuotient 0 →+ ℝ :=
  FreeAbelianGroup.lift fun v => ktClosedCoverRadialPrimitive α.1 (s.rep (v (ktSingularVertex 0 0)))

/-- The formula holds on all actual integer chains, not just on the
three loops. The correction is the value of a zero-cochain on ∂₁. -/
theorem ktActualPeriodCochain_all_integer_chains (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) :
    (ktActualSingularPeriodCochain s α).toAddMonoidHom.comp (ktSingularChainToCoeff ℝ ActualKTQuotient 1) =
      (ktIntegerWindingWeight (ktActualChartwiseHOneRealTriple (ktActualChartwiseHOneMk α))).comp
        (ktSingularWindingOnChain s) +
      (ktActualIntegerPeriodBasepointCochain s α).comp (ktSingularBoundaryOne ActualKTQuotient) := by
  apply FreeAbelianGroup.lift_ext
  intro e
  change ktActualSingularPeriodCochain s α
      (ktSingularChainToCoeff ℝ ActualKTQuotient 1 (FreeAbelianGroup.of e)) =
    ktFormPairing (ktActualChartwiseHOneRealTriple (ktActualChartwiseHOneMk α))
      (ktIntegralTripleCast (ktSingularWindingOnChain s (FreeAbelianGroup.of e))) +
    ktActualIntegerPeriodBasepointCochain s α (ktSingularBoundaryOne ActualKTQuotient (FreeAbelianGroup.of e))
  rw [ktSingularChainToCoeff_of,ktActualSingularPeriodCochain_generator,ktActualSingularEdgePeriod,
    ktActualSingularPathPeriod_label,
    ktSingularBoundaryOne_generator,map_sub]
  rw [ktActualIntegerPeriodBasepointCochain,FreeAbelianGroup.lift_apply_of,
    FreeAbelianGroup.lift_apply_of]
  have hw : ktSingularWindingOnChain s (FreeAbelianGroup.of e) =
      (deckReadout (ktNonbasedPathLabel s (ktSingularEdgePath e))).toAdd :=
    FreeAbelianGroup.lift_apply_of _ _
  rw [hw,ktRealDeckCharacter_eq_pairing (ktClosedChartwisePeriodLinear α),ktActualChartwiseHOneRealTriple_mk]
  rfl

theorem ktActualPeriodCochain_on_integer_cycles (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (c : KTSingularCyclesOne ActualKTQuotient) :
    ktActualSingularPeriodCochain s α (ktSingularChainToCoeff ℝ ActualKTQuotient 1 c.1) =
      ktActualChartwiseIntegerCyclePeriod s (ktActualChartwiseHOneMk α) c := by
  have h := DFunLike.congr_fun (ktActualPeriodCochain_all_integer_chains s α) c.1
  change _ = ktActualChartwiseIntegerCyclePeriod s (ktActualChartwiseHOneMk α) c +
    ktActualIntegerPeriodBasepointCochain s α (ktSingularBoundaryOne ActualKTQuotient c.1) at h
  rw [show ktSingularBoundaryOne ActualKTQuotient c.1 = 0 from c.2,map_zero,add_zero] at h
  exact h

theorem ktActualIntegralCycleEvaluation_periodComparison (s : KTSingularRepresentatives)
    (a : KTActualChartwiseHOne) (c : KTSingularCyclesOne ActualKTQuotient) :
    ktActualIntegralCycleEvaluation c (ktActualChartwiseSingularPeriodEquiv s a) =
      ktActualChartwiseIntegerCyclePeriod s a c := by
  rcases a with ⟨α⟩
  change ktActualIntegralCycleEvaluation c (ktActualChartwiseSingularPeriodEquiv s
    (ktActualChartwiseHOneMk α)) = _
  rw [ktActualChartwiseSingularPeriodEquiv_mk,ktActualIntegralCycleEvaluation_class]
  exact ktActualPeriodCochain_on_integer_cycles s α c

theorem ktActualIntegralCycleEvaluation_homologous (s : KTSingularRepresentatives)
    (c d : KTSingularCyclesOne ActualKTQuotient)
    (h : ktSingularHOneClass ActualKTQuotient c = ktSingularHOneClass ActualKTQuotient d)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    ktActualIntegralCycleEvaluation c b = ktActualIntegralCycleEvaluation d b := by
  obtain ⟨a,rfl⟩ := (ktActualChartwiseSingularPeriodEquiv s).surjective b
  simp only [ktActualIntegralCycleEvaluation_periodComparison,ktActualChartwiseIntegerCyclePeriod,h]

def ktActualSingularIntegralPeriodEmbedding (s : KTSingularRepresentatives) :
    Triple →+ KTActualRealSingularHOne ActualKTQuotient :=
  (ktActualChartwiseSingularPeriodEquiv s).toAddMonoidHom.comp ktActualIntegralPeriodEmbedding

theorem ktActualSingularIntegralPeriodEmbedding_injective (s : KTSingularRepresentatives) :
    Injective (ktActualSingularIntegralPeriodEmbedding s) :=
  (ktActualChartwiseSingularPeriodEquiv s).injective.comp ktActualIntegralPeriodEmbedding_injective

def ktActualSingularIntegralPeriodBasicClass (s : KTSingularRepresentatives) (i : Fin 3) :
    KTActualRealSingularHOne ActualKTQuotient :=
  ktActualChartwiseSingularPeriodEquiv s (ktActualIntegralPeriodBasicClass i)

theorem ktActualSingularIntegralPeriodEmbedding_combination (s : KTSingularRepresentatives) (n : Triple) :
    ktActualSingularIntegralPeriodEmbedding s n =
      ∑ i : Fin 3, ktSingularIntCoord n i • ktActualSingularIntegralPeriodBasicClass s i := by
  have h := congrArg (ktActualChartwiseSingularPeriodEquiv s)
    (ktActualIntegralPeriodEmbedding_combination n)
  change ktActualChartwiseSingularPeriodEquiv s (ktActualIntegralPeriodEmbedding n) = _
  simpa only [map_sum,map_zsmul,ktActualSingularIntegralPeriodBasicClass] using h

def ktActualSingularIntegralPeriodLattice (s : KTSingularRepresentatives) :
    AddSubgroup (KTActualRealSingularHOne ActualKTQuotient) :=
  (ktActualSingularIntegralPeriodEmbedding s).range

theorem ktActualSingularIntegralPeriodLattice_map_membership (s : KTSingularRepresentatives)
    (a : KTActualChartwiseHOne) :
    ktActualChartwiseSingularPeriodEquiv s a ∈ ktActualSingularIntegralPeriodLattice s ↔
      a ∈ ktActualIntegralPeriodLattice := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(ktActualChartwiseSingularPeriodEquiv s).injective hn⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,rfl⟩

theorem ktActualSingularIntegralPeriodLattice_iff_all_cycles (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (b : KTActualRealSingularHOne ActualKTQuotient) :
    b ∈ ktActualSingularIntegralPeriodLattice s ↔
      ∀ c : KTSingularCyclesOne ActualKTQuotient, ktIsIntegralRealPeriod (ktActualIntegralCycleEvaluation c b) := by
  obtain ⟨a,rfl⟩ := (ktActualChartwiseSingularPeriodEquiv s).surjective b
  simp only [ktActualSingularIntegralPeriodLattice_map_membership,ktActualIntegralCycleEvaluation_periodComparison]
  exact ktActualIntegralPeriodLattice_membership_iff_all_cycles s q a

theorem ktActualSingularIntegralPeriodLattice_iff_three_basis_cycles (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (b : KTActualRealSingularHOne ActualKTQuotient) :
    b ∈ ktActualSingularIntegralPeriodLattice s ↔
      ∀ i : Fin 3, ktIsIntegralRealPeriod (ktActualIntegralCycleEvaluation (ktActualPeriodBasisCycle s q i) b) := by
  obtain ⟨a,rfl⟩ := (ktActualChartwiseSingularPeriodEquiv s).surjective b
  simp only [ktActualSingularIntegralPeriodLattice_map_membership,ktActualIntegralCycleEvaluation_periodComparison]
  exact ktActualIntegralPeriodLattice_membership_iff_three_basis_cycles s q a

theorem ktActualSingularIntegralPeriodLattice_unique_combination (s : KTSingularRepresentatives)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    b ∈ ktActualSingularIntegralPeriodLattice s ↔
      ∃! n : Triple, b = ∑ i : Fin 3, ktSingularIntCoord n i • ktActualSingularIntegralPeriodBasicClass s i := by
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨n,ktActualSingularIntegralPeriodEmbedding_combination s n,?_⟩
    intro m hm
    apply ktActualSingularIntegralPeriodEmbedding_injective s
    rw [ktActualSingularIntegralPeriodEmbedding_combination s m,← hm]
  · rintro ⟨n,hn,_⟩
    exact ⟨n,(ktActualSingularIntegralPeriodEmbedding_combination s n).trans hn.symm⟩

theorem ktActualSingularIntegralPeriodBasicClass_dual (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (i j : Fin 3) :
    ktActualIntegralCycleEvaluation (ktActualPeriodBasisCycle s q j) (ktActualSingularIntegralPeriodBasicClass s i) =
      if i = j then 1 else 0 := by
  rw [ktActualSingularIntegralPeriodBasicClass,ktActualIntegralCycleEvaluation_periodComparison,
    ktActualChartwiseIntegerCyclePeriod_basis]
  unfold ktActualChartwisePeriodCoordinate
  rw [← ktActualIntegralPeriodEmbedding_basis,ktActualIntegralPeriodEmbedding_weights]
  fin_cases i <;> fin_cases j <;> norm_num [ktIntegralTripleCast,ktSingularIntBasis]

#print axioms ktActualIntegralCycleEvaluation_class
#print axioms ktActualIntegralCycleEvaluation_kills_integralBoundary
#print axioms ktActualPeriodCochain_all_integer_chains
#print axioms ktActualIntegralCycleEvaluation_periodComparison
#print axioms ktActualIntegralCycleEvaluation_homologous
#print axioms ktActualSingularIntegralPeriodLattice_iff_all_cycles
#print axioms ktActualSingularIntegralPeriodLattice_iff_three_basis_cycles
#print axioms ktActualSingularIntegralPeriodLattice_unique_combination
#print axioms ktActualSingularIntegralPeriodBasicClass_dual

end CannasHarness.Ch17ActualKodairaThurston
