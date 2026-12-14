import CannasHarness.Chapter17ActualKodairaThurstonChartwiseHOne
import CannasHarness.Chapter17ActualKodairaThurstonSingularCoefficientWinding

/-! The actual chartwise integer-period lattice in the order x₁,y₂,y₁.
The three tests use honest integer singular loop cycles realizing
the printed deck generators γ₃, γ₂, γ₄. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 22000

noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktPeriodBasisPrintedIndex (i : Fin 3) : Fin 4 :=
  match i.val with | 0 => 2 | 1 => 1 | _ => 3

def ktActualPeriodBasisLoop (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) : Path q q :=
  Classical.choose (ktBasedLoopLabel_surjective (s.rep q) (s.projection q) (printedLetter (ktPeriodBasisPrintedIndex i)))

theorem ktActualPeriodBasisLoop_label (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) :
    ktBasedLoopLabel (s.rep q) (s.projection q) (ktActualPeriodBasisLoop s q i) =
      printedLetter (ktPeriodBasisPrintedIndex i) :=
  Classical.choose_spec
    (ktBasedLoopLabel_surjective (s.rep q) (s.projection q) (printedLetter (ktPeriodBasisPrintedIndex i)))

def ktActualPeriodBasisCycle (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) :
    KTSingularCyclesOne ActualKTQuotient :=
  ktSingularLoopCycle (ktActualPeriodBasisLoop s q i)

theorem ktActualPeriodBasisCycle_winding (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) :
    ktActualLiteralSingularHOneEquiv s q
      (ktSingularHOneClass ActualKTQuotient (ktActualPeriodBasisCycle s q i)) =
        ktSingularIntBasis i := by
  change ktSingularHOneWinding s (ktSingularLoopCycleClass (ktActualPeriodBasisLoop s q i)) = _
  rw [ktSingularHOneWinding_loop,ktActualPeriodBasisLoop_label]
  fin_cases i
  · exact ktDeckReadout_on_printed_gamma3
  · exact ktDeckReadout_on_printed_gamma2
  · exact ktDeckReadout_on_printed_gamma4

def ktIntegralTripleCastAdd : Triple →+ KTRealTriple where
  toFun := ktIntegralTripleCast
  map_zero' := by simp [ktIntegralTripleCast]
  map_add' a b := by
    apply Prod.ext
    · simp [ktIntegralTripleCast]
    · apply Prod.ext <;> simp [ktIntegralTripleCast]

def ktActualIntegralPeriodEmbedding : Triple →+ KTActualChartwiseHOne :=
  ktActualChartwiseHOneRealTriple.symm.toAddMonoidHom.comp ktIntegralTripleCastAdd

theorem ktActualIntegralPeriodEmbedding_weights (n : Triple) :
    ktActualChartwiseHOneRealTriple (ktActualIntegralPeriodEmbedding n) = ktIntegralTripleCast n :=
  ktActualChartwiseHOneRealTriple.apply_symm_apply _

theorem ktActualIntegralPeriodEmbedding_injective : Injective ktActualIntegralPeriodEmbedding := by
  intro u v huv
  exact ktIntegralTripleCast_injective (by
    rw [← ktActualIntegralPeriodEmbedding_weights u,← ktActualIntegralPeriodEmbedding_weights v,huv])

def ktActualIntegralPeriodBasicClass (i : Fin 3) : KTActualChartwiseHOne :=
  ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (ktIntegralTripleCast (ktSingularIntBasis i)))

theorem ktActualIntegralPeriodBasicClass_named :
    ktActualIntegralPeriodBasicClass 0 = ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (1,0,0)) ∧
    ktActualIntegralPeriodBasicClass 1 = ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (0,1,0)) ∧
    ktActualIntegralPeriodBasicClass 2 = ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (0,0,1)) := by
  norm_num [ktActualIntegralPeriodBasicClass,ktIntegralTripleCast,ktSingularIntBasis]

theorem ktActualIntegralPeriodEmbedding_basis (i : Fin 3) :
    ktActualIntegralPeriodEmbedding (ktSingularIntBasis i) = ktActualIntegralPeriodBasicClass i :=
  ktActualChartwiseHOneRealTriple_inverse_coordinate _

theorem ktActualIntegralPeriodEmbedding_combination (n : Triple) :
    ktActualIntegralPeriodEmbedding n =
      ∑ i : Fin 3, ktSingularIntCoord n i • ktActualIntegralPeriodBasicClass i := by
  have h := congrArg ktActualIntegralPeriodEmbedding (ktSingularIntBasis_expansion n)
  simp only [map_sum,map_zsmul,ktActualIntegralPeriodEmbedding_basis] at h
  exact h.symm

def ktActualIntegralPeriodLattice : AddSubgroup KTActualChartwiseHOne :=
  ktActualIntegralPeriodEmbedding.range

theorem ktActualIntegralPeriodLattice_unique_combination (a : KTActualChartwiseHOne) :
    a ∈ ktActualIntegralPeriodLattice ↔
      ∃! n : Triple, a = ∑ i : Fin 3, ktSingularIntCoord n i • ktActualIntegralPeriodBasicClass i := by
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨n,ktActualIntegralPeriodEmbedding_combination n,?_⟩
    intro m hm
    apply ktActualIntegralPeriodEmbedding_injective
    rw [ktActualIntegralPeriodEmbedding_combination m,← hm]
  · rintro ⟨n,hn,_⟩
    exact ⟨n,(ktActualIntegralPeriodEmbedding_combination n).trans hn.symm⟩

def ktActualIntegralPeriodLatticeEquiv : Triple ≃+ ↥ktActualIntegralPeriodLattice :=
  AddEquiv.ofBijective
    (ktActualIntegralPeriodEmbedding.codRestrict ktActualIntegralPeriodLattice (fun n => ⟨n,rfl⟩))
    ⟨fun _ _ h => ktActualIntegralPeriodEmbedding_injective (congrArg Subtype.val h),
      fun a => by
        obtain ⟨n,hn⟩ := a.2
        exact ⟨n,Subtype.ext hn⟩⟩

def ktIsIntegralRealPeriod (x : ℝ) : Prop := ∃ n : ℤ, x = (n : ℝ)

def ktActualChartwiseIntegerHomologyPeriod (s : KTSingularRepresentatives)
    (a : KTActualChartwiseHOne) (c : KTLiteralSingularHOne ActualKTQuotient) : ℝ :=
  ktFormPairing (ktActualChartwiseHOneRealTriple a) (ktIntegralTripleCast (ktSingularHOneWinding s c))

def ktActualChartwiseIntegerCyclePeriod (s : KTSingularRepresentatives)
    (a : KTActualChartwiseHOne) (c : KTSingularCyclesOne ActualKTQuotient) : ℝ :=
  ktActualChartwiseIntegerHomologyPeriod s a (ktSingularHOneClass ActualKTQuotient c)

def ktActualChartwisePeriodCoordinate (a : KTActualChartwiseHOne) (i : Fin 3) : ℝ :=
  let w := ktActualChartwiseHOneRealTriple a
  match i.val with | 0 => w.1 | 1 => w.2.1 | _ => w.2.2

theorem ktActualChartwiseIntegerCyclePeriod_basis (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (a : KTActualChartwiseHOne) (i : Fin 3) :
    ktActualChartwiseIntegerCyclePeriod s a (ktActualPeriodBasisCycle s q i) =
      ktActualChartwisePeriodCoordinate a i := by
  change ktFormPairing (ktActualChartwiseHOneRealTriple a)
    (ktIntegralTripleCast (ktActualLiteralSingularHOneEquiv s q
      (ktSingularHOneClass ActualKTQuotient (ktActualPeriodBasisCycle s q i)))) = _
  rw [ktActualPeriodBasisCycle_winding]
  fin_cases i <;> norm_num [ktIntegralTripleCast,ktSingularIntBasis,ktFormPairing,ktActualChartwisePeriodCoordinate]

theorem ktActualIntegralPeriodLattice_membership_iff_all_cycles (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (a : KTActualChartwiseHOne) :
    a ∈ ktActualIntegralPeriodLattice ↔
      ∀ c : KTSingularCyclesOne ActualKTQuotient, ktIsIntegralRealPeriod (ktActualChartwiseIntegerCyclePeriod s a c) := by
  constructor
  · rintro ⟨n,rfl⟩ c
    let m := ktSingularHOneWinding s (ktSingularHOneClass ActualKTQuotient c)
    refine ⟨n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2,?_⟩
    change ktFormPairing (ktActualChartwiseHOneRealTriple (ktActualIntegralPeriodEmbedding n))
      (ktIntegralTripleCast m) = _
    rw [ktActualIntegralPeriodEmbedding_weights]
    simp only [ktFormPairing,ktIntegralTripleCast,Int.cast_add,Int.cast_mul]
  · intro h
    let w := ktActualChartwiseHOneRealTriple a
    have H (i : Fin 3) := h (ktActualPeriodBasisCycle s q i)
    simp only [ktActualChartwiseIntegerCyclePeriod_basis] at H
    obtain ⟨a₀,h₀⟩ := H 0
    obtain ⟨a₁,h₁⟩ := H 1
    obtain ⟨a₂,h₂⟩ := H 2
    refine ⟨(a₀,a₁,a₂),?_⟩
    apply ktActualChartwiseHOneRealTriple.injective
    rw [ktActualIntegralPeriodEmbedding_weights]
    exact (show w = ktIntegralTripleCast (a₀,a₁,a₂) from Prod.ext h₀ (Prod.ext h₁ h₂)).symm

theorem ktActualIntegralPeriodLattice_membership_iff_three_basis_cycles
    (s : KTSingularRepresentatives) (q : ActualKTQuotient) (a : KTActualChartwiseHOne) :
    a ∈ ktActualIntegralPeriodLattice ↔
      ∀ i : Fin 3, ktIsIntegralRealPeriod (ktActualChartwiseIntegerCyclePeriod s a (ktActualPeriodBasisCycle s q i)) := by
  constructor
  · intro ha i
    exact (ktActualIntegralPeriodLattice_membership_iff_all_cycles s q a).mp ha (ktActualPeriodBasisCycle s q i)
  · intro H
    let w := ktActualChartwiseHOneRealTriple a
    simp only [ktActualChartwiseIntegerCyclePeriod_basis] at H
    obtain ⟨a₀,h₀⟩ := H 0
    obtain ⟨a₁,h₁⟩ := H 1
    obtain ⟨a₂,h₂⟩ := H 2
    refine ⟨(a₀,a₁,a₂),?_⟩
    apply ktActualChartwiseHOneRealTriple.injective
    rw [ktActualIntegralPeriodEmbedding_weights]
    exact (show w = ktIntegralTripleCast (a₀,a₁,a₂) from Prod.ext h₀ (Prod.ext h₁ h₂)).symm

#print axioms ktActualPeriodBasisCycle_winding
#print axioms ktActualIntegralPeriodBasicClass_named
#print axioms ktActualIntegralPeriodEmbedding_combination
#print axioms ktActualIntegralPeriodLattice_unique_combination
#print axioms ktActualIntegralPeriodLatticeEquiv
#print axioms ktActualChartwiseIntegerCyclePeriod_basis
#print axioms ktActualIntegralPeriodLattice_membership_iff_all_cycles
#print axioms ktActualIntegralPeriodLattice_membership_iff_three_basis_cycles

end CannasHarness.Ch17ActualKodairaThurston
