import CannasHarness.Chapter17ActualKodairaThurstonSingularPeriodCochains
import CannasHarness.Chapter17ActualKodairaThurstonActualCoefficientHOne

/-! The actual period cocycle gives the degree-one comparison on the
actual quotient. Injectivity tests true lifted loops. Surjectivity uses
the signed connector identity on every chain, not dimension counting. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

private theorem ktWitnessOfZeroModuleClass (S V U : Type*)
    [CommRing S] [AddCommGroup V] [Module S V] [AddCommGroup U] [Module S U]
    (f : U →ₗ[S] V) (v : V)
    (h : ktCoeffModuleQuotientMk S V f.range v = 0) : ∃ u, f u = v :=
  (ktCoeffModuleQuotientMk_eq_zero S V f.range v).mp h

private abbrev ktActualRealWitnessOfZeroCocycleClass :=
  @ktWitnessOfZeroModuleClass ℝ (↥(KTActualRealCocycles ActualKTQuotient))
    (KTActualRealCochain ActualKTQuotient 0) inferInstance
    (KTActualRealCocycles ActualKTQuotient).addCommGroup (KTActualRealCocycles ActualKTQuotient).module
    inferInstance inferInstance (ktRealSingularCoboundaryIntoCocycles ActualKTQuotient)

private abbrev ktActualRealCocycleClass_surjective :=
  @ktCoeffModuleQuotientMk_surjective ℝ (↥(KTActualRealCocycles ActualKTQuotient)) inferInstance
    (KTActualRealCocycles ActualKTQuotient).addCommGroup (KTActualRealCocycles ActualKTQuotient).module
    (ktRealSingularCoboundaryIntoCocycles ActualKTQuotient).range

abbrev ktActualSingularPeriodClass (s : KTSingularRepresentatives) :
    KTClosedChartwiseOneForm →ₗ[ℝ] KTActualRealSingularHOne ActualKTQuotient :=
  (ktRealSingularCocycleClass ActualKTQuotient).comp (ktActualSingularPeriodCocycle s)

theorem ktActualSingularPeriodClass_zero_of_exact (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) (hα : α ∈ ktChartwiseExactSubmodule) :
    ktActualSingularPeriodClass s α = 0 := by
  obtain ⟨f,_,hf⟩ := (ktChartwiseExact_mem_iff_global_smooth_primitive α).mp hα
  change ktRealSingularCocycleClass ActualKTQuotient (ktActualSingularPeriodCocycle s α) = 0
  rw [ktActualSingularPeriodCocycle_of_primitive s α f hf]
  exact ktRealSingularCocycleClass_killsCoboundary ActualKTQuotient (ktActualSingularVertexCochain ActualKTQuotient f)

def ktActualChartwiseToSingularHOne (s : KTSingularRepresentatives) :
    KTActualChartwiseHOne →ₗ[ℝ] KTActualRealSingularHOne ActualKTQuotient where
  toFun := Quotient.lift (fun α => ktActualSingularPeriodClass s α) fun α β h => by
    have he : ktActualChartwiseHOneMk α = ktActualChartwiseHOneMk β := Quotient.sound h
    obtain ⟨f,hf,hp⟩ := (ktActualChartwiseHOne_class_eq_iff α β).mp he
    have hz := ktActualSingularPeriodClass_zero_of_exact s (α - β)
      ((ktChartwiseExact_mem_iff_global_smooth_primitive (α - β)).mpr ⟨f,hf,hp⟩)
    exact sub_eq_zero.mp ((map_sub (ktActualSingularPeriodClass s) α β).symm.trans hz)
  map_add' := by
    rintro ⟨α⟩ ⟨β⟩
    exact map_add (ktActualSingularPeriodClass s) α β
  map_smul' := by
    rintro a ⟨α⟩
    exact map_smul (ktActualSingularPeriodClass s) a α

theorem ktActualChartwiseToSingularHOne_mk (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseToSingularHOne s (ktActualChartwiseHOneMk α) = ktActualSingularPeriodClass s α := rfl

private theorem ktRealSingularLoopBoundaryZero {q : ActualKTQuotient} (p : Path q q) :
    ktSingularCoeffDOne ℝ ActualKTQuotient
      (ktSingularCoeffGen ℝ ActualKTQuotient (ktSingularPathEdge p)) = 0 := by
  rw [← ktSingularChainToCoeff_of,ktSingularCoeffDOne_commutes_with_integral,
    ktSingularBoundaryOne_path,sub_self,map_zero]

theorem ktActualChartwiseToSingularHOne_injective (s : KTSingularRepresentatives) :
    Injective (ktActualChartwiseToSingularHOne s) := by
  have hker (z : KTActualChartwiseHOne) (hz : ktActualChartwiseToSingularHOne s z = 0) : z = 0 := by
    rcases z with ⟨α⟩
    change ktActualSingularPeriodClass s α = 0 at hz
    obtain ⟨b,hb⟩ := ktActualRealWitnessOfZeroCocycleClass (ktActualSingularPeriodCocycle s α) hz
    apply (ktActualChartwiseHOne_mk_eq_zero_iff α).2
    rw [ktChartwiseExact_eq_ker_actualPeriod,LinearMap.mem_ker]
    apply Subtype.ext
    funext γ
    let q := ktProjection (0 : Phase)
    obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective (s.rep q) (s.projection q) γ
    let c := ktSingularCoeffGen ℝ ActualKTQuotient (ktSingularPathEdge p)
    have hh : ktActualSingularPeriodCochain s α c =
        ktRealSingularCoboundaryZero ActualKTQuotient b c :=
      DFunLike.congr_fun (congrArg Subtype.val hb.symm) c
    have hv : ktRealSingularCoboundaryZero ActualKTQuotient b c = 0 := by
      change b (ktSingularCoeffDOne ℝ ActualKTQuotient c) = 0
      rw [ktRealSingularLoopBoundaryZero p,map_zero]
    have h : ktActualSingularEdgePeriod s α (ktSingularPathEdge p) = 0 :=
      (ktActualSingularPeriodCochain_generator s α (ktSingularPathEdge p)).symm.trans (hh.trans hv)
    rw [ktActualSingularEdgePeriod_loop,ktActualChartwiseHOnePeriodEquiv_mk,hp] at h
    exact h
  intro z w hw
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hw,sub_self]

def ktActualRealCocycleChainQuotientLift (b : KTActualRealCocycles ActualKTQuotient) :
    KTSingularCoeffChainsModBoundaries ℝ ActualKTQuotient →ₗ[ℝ] ℝ :=
  ktCoeffModuleQuotientLift ℝ (KTSingularCoeffChain ℝ ActualKTQuotient 1)
    (ktSingularCoeffDTwo ℝ ActualKTQuotient).range b.1 (by
      rintro _ ⟨c,rfl⟩
      exact DFunLike.congr_fun b.2 c)

theorem ktActualRealCocycleChainQuotientLift_class (b : KTActualRealCocycles ActualKTQuotient)
    (c : KTSingularCoeffChain ℝ ActualKTQuotient 1) :
    ktActualRealCocycleChainQuotientLift b (ktSingularCoeffChainClass ℝ ActualKTQuotient c) = b.1 c := rfl

def ktActualRealCocycleWindingReadout (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealCocycles ActualKTQuotient) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (ktActualRealCocycleChainQuotientLift b).comp
    ((ktSingularCoeffHOneForget ℝ ActualKTQuotient).comp (ktSingularFromCoeffWinding ℝ s q))

def ktActualRealCocycleDeckCharacter (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealCocycles ActualKTQuotient) : KTRealDeckCharacter where
  val γ := ktActualRealCocycleWindingReadout s q b (ktSingularCastTriple ℝ (deckReadout γ).toAdd)
  property γ η := by
    have h : (deckReadout (γ*η)).toAdd = (deckReadout γ).toAdd + (deckReadout η).toAdd :=
      congrArg Multiplicative.toAdd (deckReadout.map_mul γ η)
    change ktActualRealCocycleWindingReadout s q b (ktSingularCastTriple ℝ (deckReadout (γ*η)).toAdd) = _
    rw [h,map_add,map_add]

def ktActualSingularPeriodBasepointCochain (s : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) : KTActualRealCochain ActualKTQuotient 0 :=
  ktActualSingularVertexCochain ActualKTQuotient fun q => ktClosedCoverRadialPrimitive α.1 (s.rep q)

private theorem ktRealCochainBoundaryOfEdge (e : KTSingularSimplex ActualKTQuotient 1) :
    ktSingularCoeffDOne ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient e) =
      ktSingularCoeffGen ℝ ActualKTQuotient (ktSingularConstant 0 (e (ktSingularVertex 1 1))) -
        ktSingularCoeffGen ℝ ActualKTQuotient (ktSingularConstant 0 (e (ktSingularVertex 1 0))) := by
  rw [← ktSingularChainToCoeff_of,ktSingularCoeffDOne_commutes_with_integral,
    ktSingularBoundaryOne_generator,map_sub,ktSingularChainToCoeff_of,ktSingularChainToCoeff_of]

theorem ktActualPeriodCochain_deckReadout (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealCocycles ActualKTQuotient) (α : KTClosedChartwiseOneForm)
    (hα : ktClosedChartwisePeriodLinear α = ktActualRealCocycleDeckCharacter s q b) :
    ktActualSingularPeriodCochain s α =
      (ktActualRealCocycleWindingReadout s q b).comp (ktSingularCoeffWindingOnChain ℝ s) +
       ktRealSingularCoboundaryZero ActualKTQuotient (ktActualSingularPeriodBasepointCochain s α) := by
  apply Finsupp.lhom_ext
  intro e a
  rw [ktSingularCoeffSingle_eq_smul_gen ℝ ActualKTQuotient e a,map_smul,map_smul]
  apply congrArg (a • ·)
  rw [ktActualSingularPeriodCochain_generator,ktActualSingularEdgePeriod,ktActualSingularPathPeriod_label,hα]
  change _ = ktActualRealCocycleWindingReadout s q b
      (ktSingularCoeffWindingOnChain ℝ s (ktSingularCoeffGen ℝ ActualKTQuotient e)) +
    ktActualSingularPeriodBasepointCochain s α
      (ktSingularCoeffDOne ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient e))
  rw [ktSingularCoeffWindingOnChain,ktSingularCoeffGen,Finsupp.linearCombination_single,one_smul]
  change _ = ktActualRealCocycleWindingReadout s q b (ktSingularCastTriple ℝ (ktSingularWindingOnEdge s e)) +
    ktActualSingularPeriodBasepointCochain s α
      (ktSingularCoeffDOne ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient e))
  rw [ktRealCochainBoundaryOfEdge,map_sub,ktActualSingularPeriodBasepointCochain,
      ktActualSingularVertexCochain_generator,ktActualSingularVertexCochain_generator]
  rfl

private theorem ktActualRealCocycle_everyChain (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealCocycles ActualKTQuotient) (c : KTSingularCoeffChain ℝ ActualKTQuotient 1) :
    b.1 c = ktActualRealCocycleWindingReadout s q b (ktSingularCoeffWindingOnChain ℝ s c) +
      ktActualRealCocycleChainQuotientLift b
        (ktSingularCoeffConnectorChain ℝ s q (ktSingularCoeffDOne ℝ ActualKTQuotient c)) := by
  have h := DFunLike.congr_fun (ktSingularCoeffClosure_on_every_chain ℝ s q) c
  change ktSingularCoeffHOneForget ℝ ActualKTQuotient
      (ktSingularFromCoeffWinding ℝ s q (ktSingularCoeffWindingOnChain ℝ s c)) =
    ktSingularCoeffChainClass ℝ ActualKTQuotient c -
      ktSingularCoeffConnectorChain ℝ s q (ktSingularCoeffDOne ℝ ActualKTQuotient c) at h
  have h' := congrArg (ktActualRealCocycleChainQuotientLift b) h
  rw [map_sub,ktActualRealCocycleChainQuotientLift_class] at h'
  change ktActualRealCocycleWindingReadout s q b (ktSingularCoeffWindingOnChain ℝ s c) = _ at h'
  linarith only [h']

theorem ktActualPeriodCocycle_matches_every_real_cocycle (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (b : KTActualRealCocycles ActualKTQuotient)
    (α : KTClosedChartwiseOneForm)
    (hα : ktClosedChartwisePeriodLinear α = ktActualRealCocycleDeckCharacter s q b) :
    b - ktActualSingularPeriodCocycle s α = ktRealSingularCoboundaryIntoCocycles ActualKTQuotient
      ((ktActualRealCocycleChainQuotientLift b).comp (ktSingularCoeffConnectorChain ℝ s q) -
        ktActualSingularPeriodBasepointCochain s α) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro c
  change b.1 c - ktActualSingularPeriodCochain s α c =
    ktActualRealCocycleChainQuotientLift b
      (ktSingularCoeffConnectorChain ℝ s q (ktSingularCoeffDOne ℝ ActualKTQuotient c)) -
    ktActualSingularPeriodBasepointCochain s α (ktSingularCoeffDOne ℝ ActualKTQuotient c)
  rw [ktActualRealCocycle_everyChain s q b c,ktActualPeriodCochain_deckReadout s q b α hα,
      LinearMap.add_apply,LinearMap.comp_apply]
  change _ + _ - (_ + ktActualSingularPeriodBasepointCochain s α
    (ktSingularCoeffDOne ℝ ActualKTQuotient c)) = _
  ring

theorem ktActualChartwiseToSingularHOne_surjective (s : KTSingularRepresentatives) :
    Surjective (ktActualChartwiseToSingularHOne s) := by
  intro z
  obtain ⟨b,hb⟩ := ktActualRealCocycleClass_surjective z
  let q := ktProjection (0 : Phase)
  obtain ⟨α,hα⟩ := ktClosedChartwisePeriod_surjective (ktActualRealCocycleDeckCharacter s q b)
  refine ⟨ktActualChartwiseHOneMk α, ?_⟩
  rw [ktActualChartwiseToSingularHOne_mk,← hb]
  have h := congrArg (ktRealSingularCocycleClass ActualKTQuotient)
    (ktActualPeriodCocycle_matches_every_real_cocycle s q b α hα)
  have h' := (map_sub (ktRealSingularCocycleClass ActualKTQuotient) b
    (ktActualSingularPeriodCocycle s α)).symm.trans h
  exact (sub_eq_zero.mp (h'.trans (ktRealSingularCocycleClass_killsCoboundary ActualKTQuotient
    ((ktActualRealCocycleChainQuotientLift b).comp (ktSingularCoeffConnectorChain ℝ s q) -
      ktActualSingularPeriodBasepointCochain s α)))).symm

def ktActualChartwiseSingularPeriodEquiv (s : KTSingularRepresentatives) :
    KTActualChartwiseHOne ≃ₗ[ℝ] KTActualRealSingularHOne ActualKTQuotient :=
  LinearEquiv.ofBijective (ktActualChartwiseToSingularHOne s)
    ⟨ktActualChartwiseToSingularHOne_injective s,ktActualChartwiseToSingularHOne_surjective s⟩

theorem ktActualChartwiseSingularPeriodEquiv_mk (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseSingularPeriodEquiv s (ktActualChartwiseHOneMk α) =
      ktRealSingularCocycleClass ActualKTQuotient (ktActualSingularPeriodCocycle s α) := rfl

theorem ktActualSingularPeriodCochain_choiceIndependent (s t : KTSingularRepresentatives)
    (α : KTClosedChartwiseOneForm) :
    ktActualSingularPeriodCochain s α = ktActualSingularPeriodCochain t α := by
  apply Finsupp.lhom_ext
  intro e a
  simp only [ktActualSingularPeriodCochain,Finsupp.linearCombination_single,
    ktActualSingularEdgePeriod,ktActualSingularPathPeriod_repIndependent s t α]

theorem ktActualChartwiseToSingularHOne_choiceIndependent (s t : KTSingularRepresentatives) :
    ktActualChartwiseToSingularHOne s = ktActualChartwiseToSingularHOne t := by
  apply LinearMap.ext
  rintro ⟨α⟩
  change ktRealSingularCocycleClass ActualKTQuotient (ktActualSingularPeriodCocycle s α) =
    ktRealSingularCocycleClass ActualKTQuotient (ktActualSingularPeriodCocycle t α)
  exact congrArg (ktRealSingularCocycleClass ActualKTQuotient)
    (Subtype.ext (ktActualSingularPeriodCochain_choiceIndependent s t α))

theorem ktActualRealSingularHOne_finrank_three (s : KTSingularRepresentatives) :
    Module.finrank ℝ (KTActualRealSingularHOne ActualKTQuotient) = 3 :=
  (ktActualChartwiseSingularPeriodEquiv s).symm.finrank_eq.trans ktActualChartwiseHOne_finrank

#print axioms ktActualSingularPeriodClass_zero_of_exact
#print axioms ktActualChartwiseToSingularHOne_injective
#print axioms ktActualPeriodCocycle_matches_every_real_cocycle
#print axioms ktActualChartwiseToSingularHOne_surjective
#print axioms ktActualChartwiseSingularPeriodEquiv_mk
#print axioms ktActualSingularPeriodCochain_choiceIndependent
#print axioms ktActualChartwiseToSingularHOne_choiceIndependent
#print axioms ktActualRealSingularHOne_finrank_three

end CannasHarness.Ch17ActualKodairaThurston
