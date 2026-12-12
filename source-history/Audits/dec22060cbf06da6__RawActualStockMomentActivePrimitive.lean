import CannasHarness.Chapter28ActualStockActivePrimitiveMatch

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9600000
noncomputable section
open Set Function Module
namespace CannasHarness.RawActualStockMomentActivePrimitive
open CannasHarness.Chapter28ActualStockMomentActiveNormalMatch
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28StockProperPeriodSaturation

def rawIntervalNormal (i : Bool) : ℝ := if i then 1 else -1
def rawInterval : Set (ℝ→L[ℝ]ℝ) := {q | ∀ i : Bool,q (rawIntervalNormal i)≤1}

theorem rawLiteralInterval_upperGerm_onlyUpperActive :
    let q : ℝ→L[ℝ]ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ W : Set (ℝ→L[ℝ]ℝ),IsOpen W ∧ (0 : ℝ→L[ℝ]ℝ)∈W ∧
      ∀ ξ∈W,q+ξ∈rawInterval ↔ ξ 1≤0 := by
  intro q
  have hq : q∈rawInterval := by
    intro i
    cases i <;> norm_num [q,rawIntervalNormal]
  obtain ⟨W,hW,h0,hG⟩ := actualFiniteMomentHalfspace_active_germ rawIntervalNormal
    (fun _↦1) q rawInterval (fun _↦Iff.rfl) hq
  refine ⟨W,hW,h0,fun ξ hξ↦(hG ξ hξ).trans ?_⟩
  change (∀ i : actualMomentActiveRows rawIntervalNormal (fun _↦1) q,
    ξ (rawIntervalNormal i.val)≤0) ↔ ξ 1≤0
  constructor
  · intro h
    exact h ⟨true,rfl⟩
  · intro h i
    have hi : i.val=true := by
      by_contra hn
      have hf : i.val=false := Bool.eq_false_of_not_eq_true hn
      have h' := i.property
      change q (rawIntervalNormal i.val)=(1:ℝ) at h'
      rw [hf] at h'
      norm_num [q,rawIntervalNormal] at h'
    simpa only [hi,rawIntervalNormal,if_true] using h

theorem rawLiteralInterval_interior_has_open_wholeGerm :
    ∃ W : Set (ℝ→L[ℝ]ℝ),IsOpen W ∧ (0 : ℝ→L[ℝ]ℝ)∈W ∧ W⊆rawInterval := by
  let q : ℝ→L[ℝ]ℝ := 0
  have hq : q∈rawInterval := fun _↦by simp [q]
  obtain ⟨W,hW,h0,hG⟩ := actualFiniteMomentHalfspace_active_germ rawIntervalNormal
    (fun _↦1) q rawInterval (fun _↦Iff.rfl) hq
  refine ⟨W,hW,h0,?_⟩
  intro ξ hξ
  have h : ξ∈actualMarkedMomentCone (fun i : actualMomentActiveRows rawIntervalNormal (fun _↦1) q↦
      rawIntervalNormal i.val) := by
    intro i
    have he := i.property
    change (0:ℝ→L[ℝ]ℝ) (rawIntervalNormal i.val)=(1:ℝ) at he
    simp at he
  have he := (hG ξ hξ).mpr h
  simpa only [q,zero_add] using he

def rawTwoSplit : Unit⊕Unit≃Fin 2 where
  toFun := Sum.elim (fun _↦0) (fun _↦1)
  invFun i := if i=0 then Sum.inl () else Sum.inr ()
  left_inv i := by cases i <;> simp
  right_inv i := by fin_cases i <;> decide

/-- Actual unimodular shear, so the left primitive is (1,1),
not a coordinate unit that a mistaken identification could preserve. -/
def rawIntegralShear : (Fin 2→ℤ)≃ₗ[ℤ](Fin 2→ℤ) where
  toFun x := ![x 0,x 0+x 1]
  invFun x := ![x 0,x 1-x 0]
  left_inv x := by
    funext i
    fin_cases i
    · rfl
    · change x 0+x 1-x 0=x 1
      omega
  right_inv x := by
    funext i
    fin_cases i
    · rfl
    · change x 0+(x 1-x 0)=x 1
      omega
  map_add' x y := by
    funext i
    fin_cases i
    · rfl
    · change (x 0+y 0)+(x 1+y 1)=(x 0+x 1)+(y 0+y 1)
      omega
  map_smul' k x := by
    funext i
    fin_cases i
    · rfl
    · change k•x 0+k•x 1=k•(x 0+x 1)
      rw [smul_add]

def rawMarkedDiagonalBasis : Basis (Unit⊕Unit) ℤ (Fin 2→ℤ) :=
  ((Pi.basisFun ℤ (Fin 2)).map rawIntegralShear).reindex rawTwoSplit.symm

theorem rawActualDiagonalLeftPrimitive :
    (actualStockMarkedLeftPeriodBasis rawMarkedDiagonalBasis ()).val=![1,1] := by
  rw [actualStockMarkedLeftPeriodBasis_val]
  rw [rawMarkedDiagonalBasis,Basis.reindex_apply,Basis.map_apply]
  change rawIntegralShear (Pi.basisFun ℤ (Fin 2) (rawTwoSplit (Sum.inl ())))=_
  have h : rawTwoSplit (Sum.inl ())=0 := rfl
  rw [h]
  funext i
  fin_cases i <;> simp [rawIntegralShear,Pi.basisFun_apply]

theorem rawActualDiagonalIntegers_allInLeftPeriodicLattice (z : Fin 2→ℤ) (hz : z 0=z 1) :
    ∃ x : Unit→ℤ,(actualStockMarkedLeftPeriodEquiv rawMarkedDiagonalBasis x).val=z := by
  have h : stockIntegralPeriodCast z=
      (z 0:ℝ)•stockIntegralPeriodCast (rawMarkedDiagonalBasis (Sum.inl ())) := by
    rw [←actualStockMarkedLeftPeriodBasis_val,rawActualDiagonalLeftPrimitive]
    funext i
    fin_cases i
    · change (z 0:ℝ)=(z 0:ℝ)*((1:ℤ):ℝ)
      norm_num
    · change (z 1:ℝ)=(z 0:ℝ)*((1:ℤ):ℝ)
      rw [hz]
      norm_num
  have hp : stockIntegralPeriodCast z∈stockLeftColumnSpan rawMarkedDiagonalBasis := by
    rw [h]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(),rfl⟩
  let y : stockProperPeriodSubmodule (stockLeftColumnSpan rawMarkedDiagonalBasis) := ⟨z,hp⟩
  obtain ⟨x,hx⟩ := (actualStockMarkedLeftPeriodEquiv rawMarkedDiagonalBasis).surjective y
  exact ⟨x,congrArg Subtype.val hx⟩

end CannasHarness.RawActualStockMomentActivePrimitive

#print axioms CannasHarness.Chapter28ActualStockNativePeriodMomentCone.actualOriginalStockMomentDualEquiv
#print axioms CannasHarness.Chapter28ActualStockNativePeriodMomentCone.actualOriginalStockMomentDualEval
#print axioms CannasHarness.Chapter28ActualStockNativePeriodMomentCone.actualOriginalStockPeriodBasis
#print axioms CannasHarness.Chapter28ActualStockNativePeriodMomentCone.actualOriginalStockPeriodBasis_jet
#print axioms CannasHarness.Chapter28ActualStockNativePeriodMomentCone.actualOriginalStockMomentGerm_transport
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualMomentActiveRows
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualFiniteMomentHalfspace_active_germ
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualOriginalStockStabilizer_closed
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualOriginalStockMomentGermActiveRows_cone_eq
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualOriginalStockMomentGermActiveRows_span
#print axioms CannasHarness.Chapter28ActualStockMomentActiveNormalMatch.actualOriginalStockStabilizer_eq_exp_of_span
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.stockLeftIntegralPart
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.actualStockBasisRealCoordinates_cast
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.actualStockMarkedLeftPeriodEquiv
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.actualStockMarkedLeftPeriodEquiv_val
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.actualStockMarkedLeftPeriodBasis
#print axioms CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis.actualStockMarkedLeftPeriodBasis_val
#print axioms CannasHarness.Chapter28ActualStockActivePrimitiveMatch.actualOriginalStockPeriodBasisCurve_ambient
#print axioms CannasHarness.Chapter28ActualStockActivePrimitiveMatch.actualOriginalStockActiveRows_nativePrimitiveMatch
#print axioms CannasHarness.RawActualStockMomentActivePrimitive.rawLiteralInterval_upperGerm_onlyUpperActive
#print axioms CannasHarness.RawActualStockMomentActivePrimitive.rawLiteralInterval_interior_has_open_wholeGerm
#print axioms CannasHarness.RawActualStockMomentActivePrimitive.rawActualDiagonalLeftPrimitive
#print axioms CannasHarness.RawActualStockMomentActivePrimitive.rawActualDiagonalIntegers_allInLeftPeriodicLattice
