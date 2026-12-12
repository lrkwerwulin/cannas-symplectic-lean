import CannasHarness.Chapter30ActualBookEuclideanMeasureSplit
import CannasHarness.Chapter30ActualCircleAngleTonelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Canonical Euclidean coordinate integration in the original
finite dimension, related to the verified unit angle Tonelli
identity without guessing a change-of-volume constant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

def bookAmbientAngleClockIndex (n : ℕ) : Fin (2*(n+1)) ≃ Fin (2*n)⊕Fin 2 :=
  (finCongr (Nat.mul_add 2 n 1)).trans finSumFinEquiv.symm

def bookAmbientAngleClockCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin (2*(n+1))) ≃L[ℝ] (EuclideanSpace ℝ (Fin (2*n))×ℝ)×ℝ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bookAmbientAngleClockIndex n)).toContinuousLinearEquiv.trans
    (bookEuclideanAngleClockSplit (Fin (2*n)))

theorem actual_book_ambient_angle_clock_volume (n : ℕ) :
    MeasurePreserving (bookAmbientAngleClockCoordinates n) :=
  (actual_book_euclidean_angle_clock_volume (Fin (2*n))).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bookAmbientAngleClockIndex n)).measurePreserving

/-- Literal ambient width-two extension of the base's exact
Euclidean coordinate columns, in the standard basis. -/
theorem actual_book_ambient_angle_clock_standard_column (n : ℕ) (j : Fin (2*(n+1))) :
    bookAmbientAngleClockCoordinates n (EuclideanSpace.single j (1:ℝ)) =
      match bookAmbientAngleClockIndex n j with
      | Sum.inl i => ((EuclideanSpace.single i (1:ℝ),0),0)
      | Sum.inr i => if i=0 then ((0,1),0) else ((0,0),1) := by
  let e := bookAmbientAngleClockIndex n
  change bookEuclideanAngleClockSplit (Fin (2*n))
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (EuclideanSpace.single j (1:ℝ)))=_
  rw [EuclideanSpace.piLpCongrLeft_single,actual_book_euclidean_angle_clock_coordinates]
  dsimp only [e]
  generalize (bookAmbientAngleClockIndex n) j = k
  cases k with
  | inl i =>
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext k
      simp [PiLp.single_apply]
    · simp
    · simp
  | inr i =>
    fin_cases i
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext k
        simp
      · simp
      · simp
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext k
        simp
      · simp
      · simp

/-- A full-dimensional true Euclidean coordinate rectangle can
be integrated exactly as the base-time marginal, with angular
mass one. This is still a coordinate theorem, not a statement
assuming the geometric manifold chart has been constructed. -/
theorem actual_book_ambient_angle_clock_rectangle_marginal (n : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin (2*n)))) (T : Set ℝ)
    (hA : MeasurableSet A) (hT : MeasurableSet T)
    (w : EuclideanSpace ℝ (Fin (2*n))×ℝ→ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢT),
      w ((bookAmbientAngleClockCoordinates n y).1.1,(bookAmbientAngleClockCoordinates n y).2) ∂volume) =
      ∫⁻ t in T, ∫⁻ x in A, w (x,t) ∂volume ∂volume := by
  let E := EuclideanSpace ℝ (Fin (2*n))
  let a : Measure E := volume
  let b : Measure ℝ := volume
  let m : Measure E := a.restrict A
  let t : Measure ℝ := b.restrict T
  let W : (E×ℝ)×ℝ→ℝ≥0∞ := fun q => w (q.1.1,q.2)
  have hW : Measurable W := hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let U : Set ((E×ℝ)×ℝ) := (A×ˢIoo 0 1)×ˢT
  have hU : MeasurableSet U := (hA.prod measurableSet_Ioo).prod hT
  change (∫⁻ y in bookAmbientAngleClockCoordinates n ⁻¹' U,
    W (bookAmbientAngleClockCoordinates n y) ∂volume)=_
  rw [(actual_book_ambient_angle_clock_volume n).setLIntegral_comp_preimage hU hW]
  change (∫⁻ q, W q ∂((a.prod b).prod b).restrict U)=_
  rw [show U=(A×ˢIoo 0 1)×ˢT from rfl,←Measure.prod_restrict,←Measure.prod_restrict]
  let big := (m.prod actualBookOpenTurnMeasure).prod t
  let time : (E×ℝ)×ℝ→ℝ := Prod.snd
  let g : ℝ→ℝ≥0∞ := fun x0 => ∫⁻ x, w (x,x0) ∂m
  have hMarginal : Measure.map time (big.withDensity W)=t.withDensity g :=
    actual_book_open_turn_tonelli m t w hw
  have h := congrArg (fun μ : Measure ℝ => μ univ) hMarginal
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,Measure.restrict_univ] at h
  exact h

#print axioms actual_book_ambient_angle_clock_volume
#print axioms actual_book_ambient_angle_clock_standard_column
#print axioms actual_book_ambient_angle_clock_rectangle_marginal
end CannasHarness.Smooth.Ch30BookCircle
