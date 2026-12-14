import CannasHarness.Chapter17ActualKodairaThurstonSingularPeriodCochains

/-! The actual integer dual cochains on the same continuous singular
simplexes, with the genuine signed coboundaries. The real extension is
defined on the actual simplex generators and commutes with the signs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 23000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

variable (X : Type*) [TopologicalSpace X]

abbrev KTActualIntegerCochain (n : ℕ) := KTSingularChain X n →+ ℤ

def ktIntegerSingularCoboundaryZero : KTActualIntegerCochain X 0 →+ KTActualIntegerCochain X 1 where
  toFun b := b.comp (ktSingularBoundaryOne X)
  map_zero' := rfl
  map_add' _ _ := rfl

def ktIntegerSingularCoboundaryOne : KTActualIntegerCochain X 1 →+ KTActualIntegerCochain X 2 where
  toFun b := b.comp (ktSingularBoundaryTwo X)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ktIntegerSingularCoboundaries_comp :
    (ktIntegerSingularCoboundaryOne X).comp (ktIntegerSingularCoboundaryZero X) = 0 := by
  apply AddMonoidHom.ext
  intro b
  apply AddMonoidHom.ext
  intro c
  change b (ktSingularBoundaryOne X (ktSingularBoundaryTwo X c)) = 0
  have h := DFunLike.congr_fun (ktSingularBoundaryOne_comp_two X) c
  change ktSingularBoundaryOne X (ktSingularBoundaryTwo X c) = 0 at h
  rw [h,map_zero]

abbrev KTActualIntegerCocycles := (ktIntegerSingularCoboundaryOne X).ker

def ktIntegerSingularCoboundaryIntoCocycles :
    KTActualIntegerCochain X 0 →+ KTActualIntegerCocycles X :=
  (ktIntegerSingularCoboundaryZero X).codRestrict (ktIntegerSingularCoboundaryOne X).ker
    (fun b => DFunLike.congr_fun (ktIntegerSingularCoboundaries_comp X) b)

abbrev KTActualIntegerSingularCohomologyOne :=
  KTActualIntegerCocycles X ⧸ (ktIntegerSingularCoboundaryIntoCocycles X).range

def ktIntegerSingularCocycleClass :
    KTActualIntegerCocycles X →+ KTActualIntegerSingularCohomologyOne X :=
  QuotientAddGroup.mk' (ktIntegerSingularCoboundaryIntoCocycles X).range

theorem ktIntegerSingularCocycleClass_surjective :
    Surjective (ktIntegerSingularCocycleClass X) :=
  QuotientAddGroup.mk'_surjective (ktIntegerSingularCoboundaryIntoCocycles X).range

theorem ktIntegerSingularCocycleClass_killsCoboundary (b : KTActualIntegerCochain X 0) :
    ktIntegerSingularCocycleClass X (ktIntegerSingularCoboundaryIntoCocycles X b) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨b,rfl⟩

/-- Apply the integer functional to the genuine generator first, cast
its value to the reals, and extend linearly along the same simplex index. -/
def ktIntegerSingularCochainToReal (n : ℕ) :
    KTActualIntegerCochain X n →+ KTActualRealCochain X n where
  toFun b := Finsupp.linearCombination ℝ fun σ => (b (FreeAbelianGroup.of σ) : ℝ)
  map_zero' := by
    apply Finsupp.lhom_ext
    intro σ a
    simp
  map_add' b d := by
    apply Finsupp.lhom_ext
    intro σ a
    simp only [Finsupp.linearCombination_single,AddMonoidHom.add_apply,
      Int.cast_add,LinearMap.add_apply,smul_add]

theorem ktIntegerSingularCochainToReal_on_generator {n : ℕ}
    (b : KTActualIntegerCochain X n) (σ : KTSingularSimplex X n) :
    ktIntegerSingularCochainToReal X n b (ktSingularCoeffGen ℝ X σ) = (b (FreeAbelianGroup.of σ) : ℝ) := by
  change Finsupp.linearCombination ℝ (fun τ => (b (FreeAbelianGroup.of τ) : ℝ)) (Finsupp.single σ 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem ktIntegerSingularCochainToReal_on_integer_chain {n : ℕ}
    (b : KTActualIntegerCochain X n) (c : KTSingularChain X n) :
    ktIntegerSingularCochainToReal X n b (ktSingularChainToCoeff ℝ X n c) = (b c : ℝ) := by
  have h : (ktIntegerSingularCochainToReal X n b).toAddMonoidHom.comp (ktSingularChainToCoeff ℝ X n) =
      (Int.castAddHom ℝ).comp b := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    change ktIntegerSingularCochainToReal X n b
      (ktSingularChainToCoeff ℝ X n (FreeAbelianGroup.of σ)) = (b (FreeAbelianGroup.of σ) : ℝ)
    rw [ktSingularChainToCoeff_of,ktIntegerSingularCochainToReal_on_generator]
  exact DFunLike.congr_fun h c

private theorem ktIntegerSingularCochainToReal_comp {m n : ℕ}
    (D : KTSingularChain X n →+ KTSingularChain X m)
    (Dreal : KTSingularCoeffChain ℝ X n →ₗ[ℝ] KTSingularCoeffChain ℝ X m)
    (h : ∀ c, Dreal (ktSingularChainToCoeff ℝ X n c) = ktSingularChainToCoeff ℝ X m (D c))
    (b : KTActualIntegerCochain X m) :
    ktIntegerSingularCochainToReal X n (b.comp D) =
      (ktIntegerSingularCochainToReal X m b).comp Dreal := by
  apply Finsupp.lhom_ext
  intro σ a
  rw [ktSingularCoeffSingle_eq_smul_gen ℝ X σ a,map_smul,map_smul]
  apply congrArg (a • ·)
  change ktIntegerSingularCochainToReal X n (b.comp D) (ktSingularCoeffGen ℝ X σ) =
    ktIntegerSingularCochainToReal X m b (Dreal (ktSingularCoeffGen ℝ X σ))
  rw [← ktSingularChainToCoeff_of,ktIntegerSingularCochainToReal_on_integer_chain,h,
    ktIntegerSingularCochainToReal_on_integer_chain]
  rfl

theorem ktIntegerSingularCochainToReal_coboundaryZero (b : KTActualIntegerCochain X 0) :
    ktIntegerSingularCochainToReal X 1 (ktIntegerSingularCoboundaryZero X b) =
      ktRealSingularCoboundaryZero X (ktIntegerSingularCochainToReal X 0 b) :=
  ktIntegerSingularCochainToReal_comp X (ktSingularBoundaryOne X)
    (ktSingularCoeffDOne ℝ X) (ktSingularCoeffDOne_commutes_with_integral ℝ X) b

theorem ktIntegerSingularCochainToReal_coboundaryOne (b : KTActualIntegerCochain X 1) :
    ktIntegerSingularCochainToReal X 2 (ktIntegerSingularCoboundaryOne X b) =
      ktRealSingularCoboundaryOne X (ktIntegerSingularCochainToReal X 1 b) :=
  ktIntegerSingularCochainToReal_comp X (ktSingularBoundaryTwo X)
    (ktSingularCoeffDTwo ℝ X) (ktSingularCoeffDTwo_commutes_with_integral ℝ X) b

def ktIntegerSingularCocycleToReal : KTActualIntegerCocycles X →+ KTActualRealCocycles X :=
  ((ktIntegerSingularCochainToReal X 1).comp (ktIntegerSingularCoboundaryOne X).ker.subtype).codRestrict
    (ktRealSingularCoboundaryOne X).ker.toAddSubgroup (by
      intro b
      change ktRealSingularCoboundaryOne X (ktIntegerSingularCochainToReal X 1 b.1) = 0
      rw [← ktIntegerSingularCochainToReal_coboundaryOne,
        show ktIntegerSingularCoboundaryOne X b.1 = 0 from b.2,map_zero])

theorem ktIntegerSingularCocycleToReal_coboundary (b : KTActualIntegerCochain X 0) :
    ktIntegerSingularCocycleToReal X (ktIntegerSingularCoboundaryIntoCocycles X b) =
      ktRealSingularCoboundaryIntoCocycles X (ktIntegerSingularCochainToReal X 0 b) :=
  Subtype.ext (ktIntegerSingularCochainToReal_coboundaryZero X b)

/-- The actual coefficient comparison on degree-one cohomology. -/
def ktActualIntegerCohomologyToReal : KTActualIntegerSingularCohomologyOne X →+ KTActualRealSingularHOne X :=
  QuotientAddGroup.lift (ktIntegerSingularCoboundaryIntoCocycles X).range
    ((ktRealSingularCocycleClass X).toAddMonoidHom.comp (ktIntegerSingularCocycleToReal X)) (by
      rintro _ ⟨b,rfl⟩
      change ktRealSingularCocycleClass X
        (ktIntegerSingularCocycleToReal X (ktIntegerSingularCoboundaryIntoCocycles X b)) = 0
      rw [ktIntegerSingularCocycleToReal_coboundary]
      exact ktRealSingularCocycleClass_killsCoboundary X (ktIntegerSingularCochainToReal X 0 b))

theorem ktActualIntegerCohomologyToReal_class (b : KTActualIntegerCocycles X) :
    ktActualIntegerCohomologyToReal X (ktIntegerSingularCocycleClass X b) =
      ktRealSingularCocycleClass X (ktIntegerSingularCocycleToReal X b) := rfl

#print axioms ktIntegerSingularCoboundaries_comp
#print axioms ktIntegerSingularCocycleClass_killsCoboundary
#print axioms ktIntegerSingularCochainToReal_on_integer_chain
#print axioms ktIntegerSingularCochainToReal_coboundaryZero
#print axioms ktIntegerSingularCochainToReal_coboundaryOne
#print axioms ktIntegerSingularCocycleToReal_coboundary
#print axioms ktActualIntegerCohomologyToReal_class

end CannasHarness.Ch17ActualKodairaThurston
