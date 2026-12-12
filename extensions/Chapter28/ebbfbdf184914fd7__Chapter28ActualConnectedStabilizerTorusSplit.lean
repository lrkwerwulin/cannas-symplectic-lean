import CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
import CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function LinearMap Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence

variable {n : ℕ} {I J : Type}

def stockLeftCirclePart (z : I→Circle) : (I⊕J)→Circle := Sum.elim z (fun _ => 1)

def stockRightCirclePart (z : J→Circle) : (I⊕J)→Circle := Sum.elim (fun _ => 1) z

def stockLeftRealPart (x : I→ℝ) : (I⊕J)→ℝ := Sum.elim x (fun _ => 0)

theorem stockPeriodization_leftPart (x : I→ℝ) :
    actualTorusPeriodization (stockLeftRealPart (J:=J) x) =
      stockLeftCirclePart (actualTorusPeriodization x) := by
  funext k
  cases k with
  | inl i => rfl
  | inr j => simp [stockLeftRealPart,stockLeftCirclePart,actualTorusPeriodization,periodOneCircle]

theorem stockLeft_mul_right_parts (z : I→Circle) (w : J→Circle) :
    stockLeftCirclePart z * stockRightCirclePart w = Sum.elim z w := by
  funext i
  cases i <;> simp [stockLeftCirclePart,stockRightCirclePart,Pi.mul_apply]

/-- True group structure gives actual uniqueness of the two circle
factors, even if one of the blocks has zero coordinates. -/
theorem actualTwoBlockTorusFactors_unique (F : ((I⊕J)→Circle)≃*(Fin n→Circle)) (z : Fin n→Circle) :
    ∃! p : (I→Circle)×(J→Circle), F (stockLeftCirclePart p.1) * F (stockRightCirclePart p.2)=z := by
  let y := F.symm z
  let p : (I→Circle)×(J→Circle) := (fun i => y (Sum.inl i),fun j => y (Sum.inr j))
  have hp0 : Sum.elim p.1 p.2=y := by
    funext i
    cases i <;> rfl
  have hp : F (stockLeftCirclePart p.1) * F (stockRightCirclePart p.2)=z := by
    rw [←map_mul,stockLeft_mul_right_parts,hp0]
    exact F.apply_symm_apply _
  refine ⟨p,hp,?_⟩
  intro q hq
  have he : Sum.elim q.1 q.2 = y := by
    apply F.injective
    rw [←stockLeft_mul_right_parts,map_mul,hq]
    exact (F.apply_symm_apply _).symm
  exact Prod.ext (funext fun i => congrFun he (Sum.inl i)) (funext fun j => congrFun he (Sum.inr j))

variable [Fintype I] [Fintype J] [DecidableEq (I⊕J)]

/-- Expansion of the actual marked Lie-coordinate equivalence in the
same real columns as the prescribed original periods. -/
theorem stockRealCoordinates_eq_cols_sum (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (t : (I⊕J)→ℝ) :
    actualStockBasisRealCoordinates B t=∑ k,t k • stockIntegralPeriodCast (B k) := by
  let b := Pi.basisFun ℝ (I⊕J)
  have h : ∑ k,t k • b k=t := by
    simpa only [b,Pi.basisFun_repr] using b.sum_repr t
  calc
    actualStockBasisRealCoordinates B t= actualStockBasisRealCoordinates B (∑ k,t k • b k) :=
      congrArg (actualStockBasisRealCoordinates B) h.symm
    _ = ∑ k,t k • stockIntegralPeriodCast (B k) := by
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [←actualStockBasisRealification_apply B k]
      rfl

theorem stockRealCoordinates_left_eq_cols_sum (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (t : I→ℝ) :
    actualStockBasisRealCoordinates B (stockLeftRealPart t) =
      ∑ k,t k • stockIntegralPeriodCast (B (Sum.inl k)) := by
  have h := stockRealCoordinates_eq_cols_sum B (stockLeftRealPart t)
  rw [Fintype.sum_sum_type] at h
  simpa only [stockLeftRealPart,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero] using h

theorem stockRealCoordinates_left_range (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    range (fun t : I→ℝ => actualStockBasisRealCoordinates B (stockLeftRealPart t)) =
      (stockLeftColumnSpan B : Set (Fin n→ℝ)) := by
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    exact ⟨t,(stockRealCoordinates_left_eq_cols_sum B t).symm⟩
  · intro h
    obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    exact ⟨t,(stockRealCoordinates_left_eq_cols_sum B t).trans ht⟩

theorem stockBasisTorusIso_left_range (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    range (fun z : I→Circle => actualStockBasisTorusIso B (stockLeftCirclePart z)) =
      actualTorusPeriodization '' (stockLeftColumnSpan B : Set (Fin n→ℝ)) := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,rfl⟩ := markedPeriodization_surjective z
    exact ⟨_,(stockRealCoordinates_left_range B) ▸ mem_range_self t,
      (actualStockBasisTorusIso_periodization B (stockLeftRealPart t)).symm.trans
       (congrArg (actualStockBasisTorusIso B) (stockPeriodization_leftPart t))⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨t,ht⟩ := (stockRealCoordinates_left_range B).symm ▸ hv
    change actualStockBasisRealCoordinates B (stockLeftRealPart t)=v at ht
    refine ⟨actualTorusPeriodization t,?_⟩
    change actualStockBasisTorusIso B (stockLeftCirclePart (actualTorusPeriodization t))=
      actualTorusPeriodization v
    rw [←stockPeriodization_leftPart,actualStockBasisTorusIso_periodization,ht]

omit [Fintype I] [Fintype J] [DecidableEq (I⊕J)] in
/-- The original closed connected H is exactly the left marked subtorus,
with the prescribed ambient period basis and a genuine complementary
block. The resulting group homeomorphism has the same forward map. -/
theorem actualConnectedStabilizer_prescribed_marked_split
    (H : Subgroup (Fin n→Circle)) (hH : IsClosed (H : Set (Fin n→Circle)))
    (hConn : IsConnected (H : Set (Fin n→Circle)))
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H)))) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin n→ℤ))
      (F : ((I⊕J)→Circle)≃*(Fin n→Circle)) (E : ((I⊕J)→Circle)≃ₜ(Fin n→Circle)),
      (∀i : I,B (Sum.inl i)=(b i : Fin n→ℤ)) ∧
      IsCompl (fullRealLineSpace (actualTorusClosedLift H)) (stockRightColumnSpan B) ∧
      (∀ z,E z=F z) ∧
      range (fun z : I→Circle => F (stockLeftCirclePart z))=(H : Set (Fin n→Circle)) ∧
      (∀ z : Fin n→Circle,∃! p : (I→Circle)×(J→Circle),
        F (stockLeftCirclePart p.1)*F (stockRightCirclePart p.2)=z) := by
  classical
  obtain ⟨J,B,hB,hcomp⟩ := actualClosedStabilizer_prescribed_period_basis_complement H hH b
  letI : Finite (I⊕J) := Module.Finite.finite_basis B
  letI : Finite I := Finite.of_injective (@Sum.inl I J) Sum.inl_injective
  letI : Finite J := Finite.of_injective (@Sum.inr I J) Sum.inr_injective
  letI : Fintype I := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let F := actualStockBasisTorusIso B
  let E := actualStockBasisTorusHomeomorph B
  refine ⟨J,B,F,E,hB,hcomp,fun _=>rfl,?_,actualTwoBlockTorusFactors_unique F⟩
  have hLeft := stockLeftColumnSpan_of_prescribed_basis _ b B hB
  rw [←actualClosedStabilizer_prescribed_period_basis_spans H hH b] at hLeft
  change (range fun z : I→Circle => actualStockBasisTorusIso B (stockLeftCirclePart z)) =
    (H : Set (Fin n→Circle))
  rw [stockBasisTorusIso_left_range,hLeft]
  exact congrArg SetLike.coe (stockConnectedStabilizer_eq_line_exponential H hH hConn).symm

end CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
