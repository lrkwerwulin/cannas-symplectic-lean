import CannasHarness.Chapter28ActualPrimitivePhaseEmbedding

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
namespace RawActualSignedMomentPhaseMatch
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28ActualSignedMomentPhaseMatch
open CannasHarness.Chapter28ActualPrimitivePhaseEmbedding
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29FiniteFacetSupportPolar

local notation "D" => ((Bool→ℝ)→L[ℝ]ℝ)

private def H : Subgroup (Bool→Circle) where
  carrier := {g | g true=1}
  one_mem' := rfl
  mul_mem' := by intro x y hx hy; change x true*y true=1; rw [show x true=1 from hx,show y true=1 from hy,one_mul]
  inv_mem' := by intro x hx; change (x true)⁻¹=1; rw [show x true=1 from hx,inv_one]

private def χ : H≃*(Unit→Circle) where
  toFun h _ := h.val false
  invFun a := ⟨fun i↦if i then 1 else a (),rfl⟩
  left_inv h := by
    apply Subtype.ext
    funext i
    cases i
    · rfl
    · exact h.property.symm
  right_inv a := by funext i; cases i; rfl
  map_mul' _ _ := rfl

private def rateR : (Unit→ℝ)→ₗ[ℝ](Bool→ℝ) where
  toFun f i := if i then 0 else f ()
  map_add' f g := by funext i; cases i <;> simp
  map_smul' r f := by funext i; cases i <;> simp

private def rateZ : (Unit→ℤ)→ₗ[ℤ](Bool→ℤ) where
  toFun f i := if i then 0 else f ()
  map_add' f g := by funext i; cases i <;> simp
  map_smul' r f := by funext i; cases i <;> simp

private theorem hCal : ActualFullPhaseCalibration H χ rateR := by
  intro a
  funext i
  cases i
  · rfl
  · simp [χ,actualTorusPeriodization,periodOneCircle,rateR]

private theorem hInt (a:Unit→ℤ) :
    rateR (realIntegerLatticePoint a)=realIntegerLatticePoint (rateZ a) := by
  funext i
  cases i <;> simp [rateR,rateZ,realIntegerLatticePoint]

private def nNeg : Bool→ℤ := fun i↦if i then 0 else -3

private theorem negativeLine (t:ℝ) :
    actualTorusPeriodization (t•realIntegerLatticePoint nNeg)∈H := by
  change Circle.exp (2*Real.pi*(t*((nNeg true:ℤ):ℝ)))=1
  simp [nNeg]

/-- Actual embedded axis, signed -3 turns, and a genuine full-H
coordinate. Numerical sign cannot collapse to absolute winding. -/
theorem raw_negative_axis_frequency :
    ∃! a:Unit→ℤ,rateR (realIntegerLatticePoint a)=realIntegerLatticePoint nNeg ∧
      ∀ t:ℝ,χ (⟨actualTorusPeriodization (t•realIntegerLatticePoint nNeg),negativeLine t⟩:H)=
        actualTorusPeriodization (t•realIntegerLatticePoint a) :=
  actualFullPhase_integralLine_readout H χ rateR hCal nNeg negativeLine

theorem raw_negative_axis_rate_value :
    ∀ t:ℝ,χ (⟨actualTorusPeriodization (t•realIntegerLatticePoint nNeg),negativeLine t⟩:H) ()=
      Circle.exp (2*Real.pi*(-3*t)) := by
  intro t
  change Circle.exp (2*Real.pi*(t*realIntegerLatticePoint nNeg false))=_
  simp only [realIntegerLatticePoint,nNeg,Bool.false_eq_true,if_false,Int.cast_neg,Int.cast_ofNat]
  congr 1
  ring

private def splitBool : Bool≃(Unit⊕Unit) where
  toFun b := if b then Sum.inr () else Sum.inl ()
  invFun := Sum.elim (fun _↦false) (fun _↦true)
  left_inv b := by cases b <;> rfl
  right_inv i := by cases i <;> rfl

private def B : Basis (Unit⊕Unit) ℤ (Bool→ℤ) := (Pi.basisFun ℤ Bool).reindex splitBool
private def R : Basis (Unit⊕Unit) ℝ (Bool→ℝ) := (Pi.basisFun ℝ Bool).reindex splitBool

private theorem hBasis (j:Unit⊕Unit) : realIntegerLatticePoint (B j)=R j := by
  funext i
  change ((B j i:ℤ):ℝ)=R j i
  cases j <;> cases i <;>
    simp [B,R,Basis.reindex_apply,splitBool]

private def normal (_:Unit) : Bool→ℝ := Pi.single false (1:ℝ)
private def bounds (_:Unit) : ℝ := 0

private theorem hRow (i:Unit) : R (Sum.inl i)=normal i := by
  cases i
  simp [R,Basis.reindex_apply,splitBool,normal]

private def P : Set D := finiteHalfspacePolytope normal bounds Finset.univ
private def μ (m:P) : D := m.val

private theorem hImage : range μ=P := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩; exact q.property
  · intro hy; exact ⟨⟨y,hy⟩,rfl⟩

private def p : P := ⟨0,by intro i hi; simp [bounds]⟩

private theorem hAxisLine (i:Unit)(t:ℝ) :
    actualTorusPeriodization (t•realIntegerLatticePoint (B (Sum.inl i)))∈H := by
  change Circle.exp (2*Real.pi*(t*realIntegerLatticePoint (B (Sum.inl i)) true))=1
  rw [hBasis,hRow]
  simp [normal]

private theorem hTest (a:Unit→ℤ) :
    (∀q:P, μ q (realIntegerLatticePoint (rateZ a))≤μ p (realIntegerLatticePoint (rateZ a))) ↔
      ∀k:Unit,0≤a k := by
  have hDir : realIntegerLatticePoint (rateZ a)=(a ():ℝ)•normal () := by
    funext i
    cases i <;> simp [rateZ,realIntegerLatticePoint,normal]
  have hread (y:D) : y (realIntegerLatticePoint (rateZ a))=(a ():ℝ)*y (normal ()) := by
    rw [hDir,map_smul,smul_eq_mul]
  have hZero : μ p=0 := rfl
  constructor
  · intro h k
    let y : D := -(ContinuousLinearMap.proj false)
    have hY : y (normal ())=(-1:ℝ) := by simp [y,normal]
    let q : P := ⟨y,by intro i hi; cases i; rw [hY]; norm_num [bounds]⟩
    have hh := h q
    rw [hZero,hread,hread] at hh
    change (a ():ℝ)*y (normal ())≤(a ():ℝ)*0 at hh
    rw [hY] at hh
    have he : 0≤(a ():ℝ) := by linarith
    cases k
    exact_mod_cast he
  · intro h q
    rw [hZero,hread,hread]
    have ha : 0≤(a ():ℝ) := by exact_mod_cast h ()
    have hq : μ q (normal ())≤0 := q.property () (Finset.mem_univ ())
    simpa only [zero_apply,mul_zero] using mul_nonpos_of_nonneg_of_nonpos ha hq

/-- In a literal real two-coordinate halfspace, a true arbitrary
complement need not be any row. The active row has precisely the
original embedded phase, determined by the signed support test. -/
theorem raw_actual_axis_halfspace_phase :
    ∃ e:Unit≃Unit,
      (∀i:Unit,B (Sum.inl i)=rateZ ((Pi.basisFun ℤ Unit) (e i))) ∧
      ∀i:Unit,∀t:ℝ,χ (⟨actualTorusPeriodization (t•realIntegerLatticePoint (B (Sum.inl i))),
        hAxisLine i t⟩:H)=Pi.mulSingle (M:=fun _:Unit↦Circle) (e i) (Circle.exp (2*Real.pi*t)) := by
  refine actualSignedMoment_matches_primitivePhases B R hBasis normal bounds Finset.univ id
    H χ rateR rateZ hCal hInt μ p hImage ?_ ?_ hRow ?_ hAxisLine hTest
  · intro i; exact Finset.mem_univ _
  · intro i; rfl
  · intro i _ _; exact ⟨i,rfl⟩

/-- Assemble the actual signed active root with the genuine full
H embedding, not merely the existence of a matching angle. -/
theorem raw_actual_axis_halfspace_embedded_mark :
    range (integerTorusHom (fun k i↦B (Sum.inl i) k))=(H:Set (Bool→Circle)) := by
  obtain ⟨e,_,hphase⟩ := raw_actual_axis_halfspace_phase
  exact actualPrimitivePhase_embedding_range H χ (fun i↦B (Sum.inl i)) e hAxisLine hphase

end RawActualSignedMomentPhaseMatch

#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualPeriodization_returns_iff_integer
#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualPeriodization_equal_iff_difference_integer
#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualFullPhase_readout_integer
#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualFullPhase_rateMap_injective
#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualFullPhase_range_eq_wholeLine
#print axioms CannasHarness.Chapter28ActualFullPhasePeriodReadout.actualFullPhase_integralLine_readout
#print axioms CannasHarness.Chapter28ActualSignedMomentPhaseMatch.actualSignedMoment_matches_primitivePhases
#print axioms RawActualSignedMomentPhaseMatch.raw_negative_axis_frequency
#print axioms RawActualSignedMomentPhaseMatch.raw_negative_axis_rate_value
#print axioms RawActualSignedMomentPhaseMatch.raw_actual_axis_halfspace_phase


#print axioms CannasHarness.Chapter28ActualPrimitivePhaseEmbedding.actualPrimitivePhase_allCircle
#print axioms CannasHarness.Chapter28ActualPrimitivePhaseEmbedding.actualPrimitivePhase_embedding_value
#print axioms CannasHarness.Chapter28ActualPrimitivePhaseEmbedding.actualPrimitivePhase_embedding_range
#print axioms CannasHarness.Chapter28ActualPrimitivePhaseEmbedding.actualPrimitivePhase_embedding_closed
#print axioms RawActualSignedMomentPhaseMatch.raw_actual_axis_halfspace_embedded_mark
