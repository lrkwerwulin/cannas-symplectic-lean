import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-! The literal ordered base, angle, clock Euclidean measure,
with no unspecified multiplicative normalization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

def bookEuclideanPairSplit : EuclideanSpace ℝ (ι⊕κ) ≃L[ℝ]
    EuclideanSpace ℝ ι×EuclideanSpace ℝ κ :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜:=ℝ) 2 (fun _ : ι⊕κ => ℝ)).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))

theorem book_euclidean_pair_split_apply (x : EuclideanSpace ℝ (ι⊕κ)) :
    bookEuclideanPairSplit ι κ x =
      (WithLp.toLp 2 (fun i => x (Sum.inl i)),WithLp.toLp 2 (fun i => x (Sum.inr i))) := rfl

theorem book_euclidean_pair_split_volume :
    MeasurePreserving (bookEuclideanPairSplit ι κ) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜:=ℝ) 2 (fun _ : ι⊕κ => ℝ)).measurePreserving

def bookEuclideanUnitEval : EuclideanSpace ℝ Unit ≃L[ℝ] ℝ :=
  (OrthonormalBasis.singleton Unit ℝ).repr.symm.toContinuousLinearEquiv

theorem book_euclidean_unit_eval_apply (x : EuclideanSpace ℝ Unit) :
    bookEuclideanUnitEval x=x () := by
  let e := (OrthonormalBasis.singleton Unit ℝ).repr
  have h := congrArg (fun z : EuclideanSpace ℝ Unit => z ()) (e.apply_symm_apply x)
  change (OrthonormalBasis.singleton Unit ℝ).repr (e.symm x) ()=x () at h
  rw [OrthonormalBasis.singleton_repr] at h
  exact h

theorem book_euclidean_unit_eval_volume : MeasurePreserving bookEuclideanUnitEval :=
  (OrthonormalBasis.singleton Unit ℝ).repr.symm.measurePreserving

private def bookEuclideanFirstAngle :
    EuclideanSpace ℝ (ι⊕Unit) ≃L[ℝ] EuclideanSpace ℝ ι×ℝ :=
  (bookEuclideanPairSplit ι Unit).trans
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr bookEuclideanUnitEval)

private def bookEuclideanNestedSplit :
    EuclideanSpace ℝ ((ι⊕Unit)⊕Unit) ≃L[ℝ] (EuclideanSpace ℝ ι×ℝ)×ℝ :=
  (bookEuclideanPairSplit (ι⊕Unit) Unit).trans
    ((bookEuclideanFirstAngle ι).prodCongr bookEuclideanUnitEval)

private theorem book_euclidean_first_angle_apply (x : EuclideanSpace ℝ (ι⊕Unit)) :
    bookEuclideanFirstAngle ι x =
      (WithLp.toLp 2 (fun i => x (Sum.inl i)),x (Sum.inr ())) := by
  change (WithLp.toLp 2 (fun i => x (Sum.inl i)),
    bookEuclideanUnitEval (WithLp.toLp 2 (fun i => x (Sum.inr i))))=_
  rw [book_euclidean_unit_eval_apply]

private theorem book_euclidean_nested_split_apply (x : EuclideanSpace ℝ ((ι⊕Unit)⊕Unit)) :
    bookEuclideanNestedSplit ι x =
      ((WithLp.toLp 2 (fun i => x (Sum.inl (Sum.inl i))),x (Sum.inl (Sum.inr ()))),
        x (Sum.inr ())) := by
  change (bookEuclideanFirstAngle ι (WithLp.toLp 2 (fun i => x (Sum.inl i))),
    bookEuclideanUnitEval (WithLp.toLp 2 (fun i => x (Sum.inr i))))=_
  rw [book_euclidean_first_angle_apply,book_euclidean_unit_eval_apply]

private theorem book_euclidean_nested_split_volume : MeasurePreserving (bookEuclideanNestedSplit ι) := by
  have h : MeasurePreserving (bookEuclideanFirstAngle ι) :=
    (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ ι)))
      book_euclidean_unit_eval_volume).comp (book_euclidean_pair_split_volume ι Unit)
  exact (MeasurePreserving.prod h book_euclidean_unit_eval_volume).comp
    (book_euclidean_pair_split_volume (ι⊕Unit) Unit)

private def bookTwoAxisUnits : Unit⊕Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i=0 then Sum.inl () else Sum.inr ()
  left_inv z := by rcases z with u|u <;> cases u <;> decide
  right_inv i := by fin_cases i <;> decide

private def bookTwoAxesReindex : ι⊕Fin 2 ≃ (ι⊕Unit)⊕Unit :=
  (Equiv.sumCongr (Equiv.refl ι) bookTwoAxisUnits.symm).trans (Equiv.sumAssoc ι Unit Unit).symm

/-- The actual ordered Euclidean decomposition, retaining the
standard basis order 0=angle, 1=clock. -/
def bookEuclideanAngleClockSplit :
    EuclideanSpace ℝ (ι⊕Fin 2) ≃L[ℝ] (EuclideanSpace ℝ ι×ℝ)×ℝ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bookTwoAxesReindex ι)).toContinuousLinearEquiv.trans
    (bookEuclideanNestedSplit ι)

theorem actual_book_euclidean_angle_clock_coordinates (x : EuclideanSpace ℝ (ι⊕Fin 2)) :
    bookEuclideanAngleClockSplit ι x=
      ((WithLp.toLp 2 (fun i => x (Sum.inl i)),x (Sum.inr 0)),x (Sum.inr 1)) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bookTwoAxesReindex ι)
  change bookEuclideanNestedSplit ι (e x)=_
  rw [book_euclidean_nested_split_apply]
  rfl

/-- Canonical Euclidean volume has exactly the usual product
normalization in every standard base-angle-clock coordinate. -/
theorem actual_book_euclidean_angle_clock_volume :
    MeasurePreserving (bookEuclideanAngleClockSplit ι) :=
  (book_euclidean_nested_split_volume ι).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bookTwoAxesReindex ι)).measurePreserving

theorem actual_book_euclidean_angle_clock_box
    (A : Set (EuclideanSpace ℝ ι)) (D T : Set ℝ)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hT : MeasurableSet T) :
    (volume : Measure (EuclideanSpace ℝ (ι⊕Fin 2)))
      (bookEuclideanAngleClockSplit ι ⁻¹' ((A×ˢD)×ˢT)) =
        (volume A * volume D) * volume T := by
  rw [(actual_book_euclidean_angle_clock_volume ι).measure_preimage (hA.prod hD |>.prod hT).nullMeasurableSet]
  change ((volume : Measure (EuclideanSpace ℝ ι)).prod (volume : Measure ℝ)).prod
    (volume : Measure ℝ) ((A×ˢD)×ˢT)=_
  rw [Measure.prod_prod,Measure.prod_prod]

#print axioms book_euclidean_pair_split_volume
#print axioms book_euclidean_unit_eval_volume
#print axioms actual_book_euclidean_angle_clock_coordinates
#print axioms actual_book_euclidean_angle_clock_volume
#print axioms actual_book_euclidean_angle_clock_box
end CannasHarness.Smooth.Ch30BookCircle
