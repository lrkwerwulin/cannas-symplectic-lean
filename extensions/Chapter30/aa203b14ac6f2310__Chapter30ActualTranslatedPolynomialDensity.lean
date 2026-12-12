import CannasHarness.Chapter30ActualTorusProductLebesgueCoordinates
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The actual translated clock from the local coupling tube
is a stock Haar translation, and translates the actual
multivariate polynomial without increasing its total degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I : Type*} [Fintype I]
local notation "Y" => I→ℝ

def bookActualTorusTranslatedMvPolynomial (a : Y) (Q : MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (-a i)) Q

omit [Fintype I] in
theorem book_actual_torus_translated_polynomial_eval (a x : Y) (Q : MvPolynomial I ℝ) :
    MvPolynomial.eval x (bookActualTorusTranslatedMvPolynomial a Q)=MvPolynomial.eval (x-a) Q := by
  have h : (MvPolynomial.eval x).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i+MvPolynomial.C (-a i)))=
      MvPolynomial.eval (x-a) := by
    ext i <;> simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h Q

omit [Fintype I] in
theorem book_actual_torus_translated_polynomial_degree (a : Y) (Q : MvPolynomial I ℝ) :
    (bookActualTorusTranslatedMvPolynomial a Q).totalDegree≤Q.totalDegree := by
  classical
  let g : I→MvPolynomial I ℝ := fun i => MvPolynomial.X i + MvPolynomial.C (-a i)
  let T : MvPolynomial I ℝ→+*MvPolynomial I ℝ := MvPolynomial.eval₂Hom MvPolynomial.C g
  have hRep : T Q=∑ m∈Q.support, T (MvPolynomial.monomial m (Q.coeff m)) := by
    simpa only [map_sum] using congrArg T Q.as_sum
  change (T Q).totalDegree≤Q.totalDegree
  rw [hRep]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have hG (i : I) : (g i).totalDegree≤1 := by
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have hMon : T (MvPolynomial.monomial m (Q.coeff m)) =
      MvPolynomial.C (Q.coeff m)*∏ i∈m.support,g i^(m i) := by
    change MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial m (Q.coeff m))=_
    rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
  rw [hMon]
  calc
    _ ≤ (MvPolynomial.C (Q.coeff m) : MvPolynomial I ℝ).totalDegree+
        (∏ i∈m.support,g i^(m i)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ m.sum (fun _ e => e) := by
      rw [MvPolynomial.totalDegree_C,zero_add,Finsupp.sum]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hi := Nat.mul_le_mul_left (m i) (hG i)
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa only [mul_one] using hi)
    _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm

theorem book_actual_torus_translated_density
    {M : Type*} [MeasurableSpace M] (η : Measure M) (f : M→Y) (hf : Measurable f)
    (a : Y) (c : ℝ) (Q : MvPolynomial I ℝ)
    (h : Measure.map (fun p => f p-a) η =
      ((volume : Measure Y).restrict (ball 0 c)).withDensity
        (fun t => ENNReal.ofReal (MvPolynomial.eval t Q))) :
    Measure.map f η=((volume : Measure Y).restrict (ball a c)).withDensity
      (fun t => ENNReal.ofReal (MvPolynomial.eval t (bookActualTorusTranslatedMvPolynomial a Q))) := by
  let ν : Measure Y := volume
  let A : Y→Y := fun x => a+x
  let B : Set Y := ball 0 c
  let b : Set Y := ball a c
  have hA : MeasurePreserving A ν ν := measurePreserving_add_left ν a
  have hE : MeasurableEmbedding A := (Homeomorph.addLeft a).measurableEmbedding
  have hSub : Measurable (fun p => f p-a) := hf.sub measurable_const
  have hF : A ∘ (fun p => f p-a)=f := by
    funext p
    change a+(f p-a)=f p
    abel
  have hB : A '' B=b := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      change dist (a+t) a<c
      change dist t 0<c at ht
      simpa only [dist_eq_norm,add_sub_cancel_left,sub_zero] using ht
    · intro hx
      refine ⟨x-a,?_ ,by dsimp [A]; abel⟩
      change dist (x-a) 0<c
      change dist x a<c at hx
      simpa only [dist_eq_norm,sub_zero] using hx
  have hNat (T : Set Y) : A '' (A ⁻¹' T∩B)=T∩b := by
    rw [←hB]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,x,hx.2,rfl⟩
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
  refine Measure.ext fun T hT => ?_
  rw [←hF,←Measure.map_map hA.measurable hSub,h,
    Measure.map_apply hA.measurable hT,withDensity_apply _ (hA.measurable hT),
    withDensity_apply _ hT,Measure.restrict_restrict (hA.measurable hT),Measure.restrict_restrict hT]
  change (∫⁻ t in A ⁻¹' T∩B,ENNReal.ofReal (MvPolynomial.eval t Q) ∂ν)=
    ∫⁻ t in T∩b,ENNReal.ofReal (MvPolynomial.eval t (bookActualTorusTranslatedMvPolynomial a Q)) ∂ν
  rw [←hNat T,←hA.setLIntegral_comp_emb hE _ (A ⁻¹' T∩B)]
  apply lintegral_congr
  intro t
  rw [book_actual_torus_translated_polynomial_eval,show A t-a=t from by dsimp [A]; abel]

#print axioms book_actual_torus_translated_polynomial_eval
#print axioms book_actual_torus_translated_polynomial_degree
#print axioms book_actual_torus_translated_density
end CannasHarness.Smooth.Ch30BookCircle
