import CannasHarness.Chapter30ActualOriginalTorusDHLocalPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Exact polynomial identity on genuine nonempty open overlap
of the same original vector DH measure. No polynomial gluing
assumption or density theorem for rational lines. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Polynomial ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I : Type} [Fintype I]
local notation "Y" => I→ℝ

omit [Fintype I] in
theorem book_actual_torus_mv_polynomial_eval_continuous (Q : MvPolynomial I ℝ) :
    Continuous (fun x : Y => MvPolynomial.eval x Q) := by
  classical
  have h : (fun x : Y => MvPolynomial.eval x Q)=
      fun x => ∑ s∈Q.support,Q.coeff s*s.prod (fun i a => x i^a) := by
    funext x
    simpa only [map_sum,MvPolynomial.eval_monomial] using congrArg (MvPolynomial.eval x) Q.as_sum
  rw [h]
  apply continuous_finsetSum
  intro s _
  exact continuous_const.mul (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow (s i)))

theorem book_native_vector_DH_on_window_restrict (ν : Measure Y) (U V : Set Y) (Q : MvPolynomial I ℝ)
    (hV : MeasurableSet V) (hVU : V⊆U) (hQ : BookNativeVectorDHOnWindow ν U Q) :
    BookNativeVectorDHOnWindow ν V Q := by
  refine ⟨fun x hx => hQ.1 x (hVU hx),?_⟩
  have h := congrArg (fun τ : Measure Y => τ.restrict V) hQ.2
  change (ν.restrict U).restrict V=(((volume : Measure Y).restrict U).withDensity _).restrict V at h
  rw [Measure.restrict_restrict hV,restrict_withDensity hV,Measure.restrict_restrict hV,
    inter_eq_left.mpr hVU] at h
  exact h

def bookActualMvPolynomialOnNativeLine (a b : Y) (Q : MvPolynomial I ℝ) : ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i)+Polynomial.C (b i-a i)*Polynomial.X) Q

omit [Fintype I] in
theorem book_actual_mv_polynomial_on_native_line_eval (a b : Y) (Q : MvPolynomial I ℝ) (t : ℝ) :
    (bookActualMvPolynomialOnNativeLine a b Q).eval t=MvPolynomial.eval (a+t • (b-a)) Q := by
  have h : (Polynomial.evalRingHom t).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i : I => Polynomial.C (a i)+Polynomial.C (b i-a i)*Polynomial.X)) =
      MvPolynomial.eval (a+t • (b-a)) := by
    ext i <;> simp [mul_comm]
  exact DFunLike.congr_fun h Q

omit [Fintype I] in
/-- Infinite real comparison only along the genuine line
through one point of the overlap and the arbitrary target. -/
theorem book_actual_mv_polynomial_eq_everywhere_of_open
    (U : Set Y) (hU : IsOpen U) (hN : U.Nonempty) (P Q : MvPolynomial I ℝ)
    (hEq : EqOn (fun x => MvPolynomial.eval x P) (fun x => MvPolynomial.eval x Q) U) :
    ∀ b : Y,MvPolynomial.eval b P=MvPolynomial.eval b Q := by
  obtain ⟨a,ha⟩ := hN
  intro b
  let L : ℝ→Y := fun t => a+t • (b-a)
  have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hA : L 0=a := by simp [L]
  have hx : (0:ℝ)∈L ⁻¹' U := by change L 0∈U; rwa [hA]
  obtain ⟨l,r,hs,hS⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hU.preimage hL).mem_nhds hx)
  let p : ℝ[X] := bookActualMvPolynomialOnNativeLine a b P
  let q : ℝ[X] := bookActualMvPolynomialOnNativeLine a b Q
  have hpq : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq p q
    apply (Set.Ioo_infinite (hs.1.trans hs.2)).mono
    intro t ht
    change p.eval t=q.eval t
    rw [show p.eval t=MvPolynomial.eval (L t) P from book_actual_mv_polynomial_on_native_line_eval a b P t,
      show q.eval t=MvPolynomial.eval (L t) Q from book_actual_mv_polynomial_on_native_line_eval a b Q t]
    exact hEq (hS ht)
  have h := congrArg (Polynomial.eval (1:ℝ)) hpq
  change p.eval 1=q.eval 1 at h
  have hB : L 1=b := by dsimp [L]; simp only [one_smul]; abel
  rwa [show p.eval 1=MvPolynomial.eval (L 1) P from book_actual_mv_polynomial_on_native_line_eval a b P 1,
    show q.eval 1=MvPolynomial.eval (L 1) Q from book_actual_mv_polynomial_on_native_line_eval a b Q 1,hB] at h

theorem actual_book_native_vector_DH_polynomials_agree_on_open_overlap
    (ν : Measure Y) (U V : Set Y) (P Q : MvPolynomial I ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : (U∩V).Nonempty) (hP : BookNativeVectorDHOnWindow ν U P) (hQ : BookNativeVectorDHOnWindow ν V Q) :
    ∀ b : Y,MvPolynomial.eval b P=MvPolynomial.eval b Q := by
  let W := U∩V
  have hW : IsOpen W := hU.inter hV
  have hp := book_native_vector_DH_on_window_restrict ν U W P hW.measurableSet inter_subset_left hP
  have hq := book_native_vector_DH_on_window_restrict ν V W Q hW.measurableSet inter_subset_right hQ
  let f : Y→ℝ≥0∞ := fun x => ENNReal.ofReal (MvPolynomial.eval x P)
  let g : Y→ℝ≥0∞ := fun x => ENNReal.ofReal (MvPolynomial.eval x Q)
  have hF : Continuous f := ENNReal.continuous_ofReal.comp (book_actual_torus_mv_polynomial_eval_continuous P)
  have hG : Continuous g := ENNReal.continuous_ofReal.comp (book_actual_torus_mv_polynomial_eval_continuous Q)
  have he : f=ᵐ[(volume : Measure Y).restrict W] g :=
    (withDensity_eq_iff_of_sigmaFinite hF.measurable.aemeasurable hG.measurable.aemeasurable).mp
      (hp.2.symm.trans hq.2)
  have hOn : EqOn f g W := Measure.eqOn_open_of_ae_eq he hW hF.continuousOn hG.continuousOn
  apply book_actual_mv_polynomial_eq_everywhere_of_open W hW hUV P Q
  intro x hx
  have h := congrArg ENNReal.toReal (hOn hx)
  simpa only [f,g,ENNReal.toReal_ofReal (hp.1 x hx),ENNReal.toReal_ofReal (hq.1 x hx)] using h

#print axioms book_actual_torus_mv_polynomial_eval_continuous
#print axioms book_native_vector_DH_on_window_restrict
#print axioms book_actual_mv_polynomial_on_native_line_eval
#print axioms book_actual_mv_polynomial_eq_everywhere_of_open
#print axioms actual_book_native_vector_DH_polynomials_agree_on_open_overlap
end CannasHarness.Smooth.Ch30BookCircle
