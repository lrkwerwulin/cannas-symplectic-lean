import CannasHarness.Chapter28LiteralEuclideanTransitionPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28FiniteComplexRealSlice

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

omit [Fintype ι] [DecidableEq ι] in
/-- The original actual polar point lies in the disk when its real
squared radii lie in the half box; the true moment radii are exactly
those real coordinates, including all zero coordinates. -/
theorem actualBookPolar_point_and_radii (r : ℝ) (hr : 0<r) (p : P)
    (hp : p.2∈finiteHalfMomentCorner (r^2)) :
    finiteBookPolar (fun _↦(1:ℂ)) p∈actualComplexPolydisk r ∧
      actualComplexMomentRadii (finiteBookPolar (fun _↦(1:ℂ)) p)=p.2 := by
  constructor
  · intro i hi
    change ‖finiteBookPolar (fun _↦(1:ℂ)) p i‖<r
    have h := bookPolarScalar_norm (1:ℂ) (p.1 i,p.2 i) norm_one
    change ‖finiteBookPolar (fun _↦(1:ℂ)) p i‖=Real.sqrt (p.2 i) at h
    rw [h]
    exact (Real.sqrt_lt' hr).mpr (hp i hi).2
  · funext i
    exact finiteBookPolar_squared_norm (fun _↦(1:ℂ)) p i norm_one (hp i (mem_univ i)).1

variable (F : (ι→ℂ)→(ι→ℂ)) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (actualComplexPolydisk r))
  (hN : ∀z∈actualComplexPolydisk r,∀i : ι,‖F z i‖=‖z i‖)
  (hEq : ∀z∈actualComplexPolydisk r,∀t : ι→Circle,F (finiteCircleRotate t z)=finiteCircleRotate t (F z))
  (hSym : ∀z∈actualComplexPolydisk r,∀v w : ι→ℂ,
    complexEuclideanSymplecticTensor (fderiv ℝ F z v) (fderiv ℝ F z w)=
      complexEuclideanSymplecticTensor v w)
local notation "D" => finiteHalfMomentCorner (ι:=ι) (r^2)
local notation "A" => euclideanTransitionPhase F

include hr hF hN hEq hSym in
/-- For the actual finite complex marked toric model, a literal smooth
equivariant radius-preserving symplectic map induces a genuine
relative smooth logarithm whose one-form is closed in the actual
within-derivative sense. Regular shear preservation is DERIVED from
the native original complex symplectic equation, not assumed. This is
local to the polydisk model, not a construction of arbitrary toric
chart transitions or global uniqueness. -/
theorem actualEuclideanCornerSymplecticLift_exists (c : V) (hc : c∈D) :
    ∃ e : ℝ,0<e ∧
      ContDiffOn ℝ ∞ (cornerPeriodOneLift A c) (Metric.ball c e∩D) ∧
      cornerPeriodOneLift A c c=0 ∧
      (∀q∈Metric.ball c e∩D,∀u v : V,
        cornerDot v (fderivWithin ℝ (cornerPeriodOneLift A c) (Metric.ball c e∩D) q u)=
          cornerDot u (fderivWithin ℝ (cornerPeriodOneLift A c) (Metric.ball c e∩D) q v)) ∧
      ∀p : P,p.2∈Metric.ball c e∩D→
        F (finiteBookPolar (fun _↦(1:ℂ)) p)=finiteBookPolar (A c)
          (actualBookAngleShear (cornerPeriodOneLift A c) p) := by
  let τ := cornerPeriodOneLift A c
  have hA := euclideanTransitionPhase_contDiff F r hr hF hEq
  have hUnit := euclideanTransitionPhase_unit F r hr hF hN
  obtain ⟨e,he,hτ,hCenter,hLift⟩ := actualCornerPeriodOneLift_exists A D c hA hc hUnit
  have hEqP (p : P) (hp : p.2∈Metric.ball c e∩D) :
      F (finiteBookPolar (fun _↦(1:ℂ)) p)=finiteBookPolar (A c) (actualBookAngleShear τ p) := by
    have ⟨hZ,hR⟩ := actualBookPolar_point_and_radii r hr p hp.2
    apply finiteBookPolar_shear_conjugacy F (A c) A τ p
    · intro i
      have h := euclideanTransitionPhase_reconstruct F r hr hF hN hEq _ hZ i
      rw [hR] at h
      exact h
    · intro i
      exact hLift p.2 hp i
  let S := Metric.ball c e∩finitePositiveMomentCorner (ι:=ι) (r^2)
  have hS : IsOpen S := Metric.isOpen_ball.inter (finitePositiveMomentCorner_isOpen _)
  have hSD : S⊆Metric.ball c e∩D :=
    inter_subset_inter_right _ (finitePositiveMomentCorner_subset_half _)
  have hReg (q : V) (hq : q∈S) : ∀v w : P,
      cornerCanonicalTensor (cornerAngleShear (fderiv ℝ τ q) v) (cornerAngleShear (fderiv ℝ τ q) w)=
        cornerCanonicalTensor v w := by
    let p : P := ((0:V),q)
    have hp : p.2∈S := hq
    have hpP (i : ι) : 0<p.2 i := (hq.2 i (mem_univ i)).1
    let z := finiteBookPolar (fun _↦(1:ℂ)) p
    have hz : z∈actualComplexPolydisk r := (actualBookPolar_point_and_radii r hr p (hSD hp).2).1
    have hFn : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF.contDiffAt ((actualComplexPolydisk_isOpen (ι:=ι) r).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hτn : HasFDerivAt τ (fderiv ℝ τ p.2) p.2 :=
      (((hτ.mono hSD).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact regularBookShear_preserves_of_actual_transition F (A c) τ S hS p hp hpP
      (hUnit c hc) _ _ hFn hτn (hSym z hz) (fun y hy↦hEqP y (hSD hy))
  refine ⟨e,he,hτ,hCenter,?_,hEqP⟩
  intro q hq
  have h := finiteMomentCorner_shear_extends τ c e (r^2) (sq_pos_of_pos hr) hτ hReg q hq
  exact (cornerAngleShear_symplectic_iff _).mp h
end CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift
