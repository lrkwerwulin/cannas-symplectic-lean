import CannasHarness.Chapter28ActualStockAmbientHaarAverage
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualStockHaarSliceMetric
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {E ι:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- Every real bilinear form on the actual finite-dimensional normed
model is jointly continuous. The proof expands one slot in a true
finite basis; no supplied positive norm or inner product is used. -/
theorem actualFiniteRealBilinear_continuous (B:BilinForm ℝ E) :
    Continuous (fun q:E×E↦B q.1 q.2) := by
  let b := Module.finBasis ℝ E
  have he (x y:E) : B x y=∑i,(b.repr x i)*B (b i) y := by
    calc
      B x y=B (∑i,b.repr x i • b i) y := congrArg (fun z:E↦B z y) (b.sum_repr x).symm
      _=_ := by
        rw [_root_.map_sum]
        simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hb (i:Fin (finrank ℝ E)) : Continuous (fun x:E↦b.repr x i) := by
    have h := (continuous_apply i).comp b.equivFunL.continuous
    change Continuous (fun x:E↦b.equivFun x i) at h
    simpa only [Basis.equivFun_apply] using h
  have hc (i:Fin (finrank ℝ E)) : Continuous (fun y:E↦B (b i) y) :=
    (B (b i)).toContinuousLinearMap.continuous
  exact (continuous_finsetSum _ (fun i _↦(hb i).comp continuous_fst |>.mul ((hc i).comp continuous_snd))).congr
    (fun q↦(he q.1 q.2).symm)

omit [FiniteDimensional ℝ E] in
/-- An actual positive dot form from any finite linear coordinate basis,
on the original carrier and with the old ambient norm untouched. -/
def actualSliceBasisDot [Fintype ι] (b:Basis ι ℝ E) : BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y↦∑i,b.equivFun x i*b.equivFun y i)
    (by intro x y z; simp [map_add,add_mul,Finset.sum_add_distrib])
    (by intro t x y; simp [map_smul,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (by intro x y z; simp [map_add,mul_add,Finset.sum_add_distrib])
    (by intro t x y; simp [map_smul,smul_eq_mul,mul_left_comm,Finset.mul_sum])

omit [FiniteDimensional ℝ E] in
theorem actualSliceBasisDot_symmetric [Fintype ι] (b:Basis ι ℝ E) (x y:E) :
    actualSliceBasisDot b x y=actualSliceBasisDot b y x := by
  change (∑i,b.equivFun x i*b.equivFun y i)=∑i,b.equivFun y i*b.equivFun x i
  simp only [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem actualSliceBasisDot_positive [Fintype ι] (b:Basis ι ℝ E) (x:E) (hx:x≠0) :
    0<actualSliceBasisDot b x x := by
  classical
  have hab : b.equivFun x≠0 := by
    intro h
    exact hx (b.equivFun.injective (h.trans (map_zero b.equivFun).symm))
  have hi : ∃i:ι,b.equivFun x i≠0 := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i,hi⟩ := hi
  change 0<(∑j,b.equivFun x j*b.equivFun x j)
  exact Finset.sum_pos' (fun j _↦mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

variable {K:Type} [Fintype K]
local notation "T" => (K→Circle)
local instance stockMeasurable : MeasurableSpace T := borel T
local instance stockBorel : BorelSpace T := ⟨rfl⟩

omit [Fintype K] in
private theorem actualStockSliceMetric_integrand_continuous (R:T→*(E≃L[ℝ]E))
    (hR:Continuous (fun t:T↦(R t).toContinuousLinearMap)) (B:BilinForm ℝ E) (x y:E) :
    Continuous (fun t:T↦B (R t x) (R t y)) :=
  (actualFiniteRealBilinear_continuous B).comp
    ((hR.clm_apply continuous_const).prodMk (hR.clm_apply continuous_const))

private theorem actualStockSliceMetric_integrable (R:T→*(E≃L[ℝ]E))
    (hR:Continuous (fun t:T↦(R t).toContinuousLinearMap)) (B:BilinForm ℝ E) (x y:E) :
    Integrable (fun t:T↦B (R t x) (R t y)) (actualStockAmbientProbabilityHaar K) :=
  (actualStockSliceMetric_integrand_continuous R hR B x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The true normalized Haar average as a real bilinear form on E,
rather than a formal invariant inner product added as an input. -/
def actualStockHaarSliceMetric (R:T→*(E≃L[ℝ]E))
    (hR:Continuous (fun t:T↦(R t).toContinuousLinearMap)) (B:BilinForm ℝ E) : BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y↦∫t:T,B (R t x) (R t y) ∂actualStockAmbientProbabilityHaar K)
    (by
      intro x y z
      simp_rw [map_add,LinearMap.add_apply]
      exact integral_add (actualStockSliceMetric_integrable R hR B x z)
        (actualStockSliceMetric_integrable R hR B y z))
    (by
      intro t x y
      simp_rw [map_smul,LinearMap.smul_apply]
      exact integral_smul t _)
    (by
      intro x y z
      simp_rw [map_add]
      exact integral_add (actualStockSliceMetric_integrable R hR B x y)
        (actualStockSliceMetric_integrable R hR B x z))
    (by
      intro t x y
      simp_rw [map_smul]
      exact integral_smul t _)

/-- Compactness attains the strictly positive minimum of the genuine
integrand on the full group. Invariance is literal Haar translation;
the use of left Haar for a right translate is justified by the true
stock group being abelian. -/
theorem actualStockHaarSliceMetric_properties (R:T→*(E≃L[ℝ]E))
    (hR:Continuous (fun t:T↦(R t).toContinuousLinearMap)) (B:BilinForm ℝ E)
    (hSym:∀x y:E,B x y=B y x) (hPos:∀x:E,x≠0→0<B x x) :
    let G := actualStockHaarSliceMetric R hR B
    (∀x y:E,G x y=G y x) ∧ (∀x:E,x≠0→0<G x x) ∧
      ∀(t:T)(x y:E),G (R t x) (R t y)=G x y := by
  let μ := actualStockAmbientProbabilityHaar K
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact integral_congr_ae (Eventually.of_forall (fun g↦hSym (R g x) (R g y)))
  · intro x hx
    let f (t:T) := B (R t x) (R t x)
    have hC : Continuous f := actualStockSliceMetric_integrand_continuous R hR B x x
    obtain ⟨t,_ht,hMin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ:Set T).Nonempty)
      hC.continuousOn
    have hPosF (g:T) : 0<f g :=
      hPos (R g x) (fun h↦hx ((R g).injective (h.trans ((R g).map_zero).symm)))
    have hle : (∫_:T,f t ∂μ)≤∫g:T,f g ∂μ :=
      integral_mono (integrable_const _) (actualStockSliceMetric_integrable R hR B x x)
        (fun g↦hMin (mem_univ g))
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hle
    exact (hPosF t).trans_le hle
  · intro g x y
    change (∫t:T,B (R t (R g x)) (R t (R g y)) ∂μ)=∫t:T,B (R t x) (R t y) ∂μ
    have hShift (t:T) : B (R t (R g x)) (R t (R g y))=B (R (g*t) x) (R (g*t) y) := by
      rw [mul_comm g t,map_mul]
      rfl
    simp_rw [hShift]
    exact actualStockAmbientHaar_integral_mul_left (fun t:T↦B (R t x) (R t y)) g

#print axioms actualFiniteRealBilinear_continuous
#print axioms actualSliceBasisDot_positive
#print axioms actualStockHaarSliceMetric_properties
end CannasHarness.Chapter28ActualStockHaarSliceMetric
