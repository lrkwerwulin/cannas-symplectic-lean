import CannasHarness.Chapter30ActualCouplingChartContinuousFamily
import CannasHarness.Chapter30ActualVectorPolynomialProductMarginal

/-! On one genuine precompact base-chart cell the actual native
coupling-chart symplectic volume coefficient has a genuine vector
polynomial marginal. Global manifold volume comparison is separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace Module
open scoped BigOperators ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I F Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {c : ℝ}
local notation "Y" => I→ℝ
local notation "H" => F×Y
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
private theorem book_actual_mv_poly_family_measurable_eval
    (q : F→MvPolynomial I ℝ) (d : ℕ) (hD : ∀ y,(q y).totalDegree≤d)
    (hM : ∀ m,Measurable (fun y => (q y).coeff m)) :
    Measurable (fun p : H => MvPolynomial.eval p.2 (q p.1)) := by
  have h : (fun p : H => MvPolynomial.eval p.2 (q p.1))=
      fun p => ∑ s∈bookVectorDegreeIndices d,(q p.1).coeff s*s.prod (fun i e => p.2 i^e) :=
    funext fun p => book_vector_polynomial_eval_fixed_degree (q p.1) (hD p.1) p.2
  rw [h]
  apply Finset.measurable_sum
  intro s _
  apply ((hM s).comp measurable_fst).mul
  exact Finset.measurable_prod _ (fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const (s i))

theorem book_actual_coupling_chart_vector_polynomial_marginal {n : ℕ}
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z₀ : Z) (b : Basis (PairIndex n) ℝ H)
    (J : Finset (PairIndex n)) (hJ : ∀ j∈J,(b j).1=0)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsSymplectic)
    (μ : Measure F) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (ν : Measure Y) [SFinite ν] (S K : Set F)
    (hS : MeasurableSet S) (hSK : S⊆K) (hK : IsCompact K) (hKU : K⊆(chartAt F z₀).target) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
    let a (p : H) := ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b
      (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) p))).det)
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-J.card ∧
      (∀ t∈ball 0 c,0≤MvPolynomial.eval t Q) ∧
      Measure.map (Prod.snd : H→Y) (((μ.restrict S).prod (ν.restrict (ball 0 c))).withDensity a)=
        (ν.restrict (ball 0 c)).withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q)) := by
  classical
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let U := (chartAt F z₀).target
  let V : Set Y := ball 0 c
  let m := μ.restrict S
  let l := ν.restrict V
  let a (p : H) := ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b
    (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) p))).det)
  obtain ⟨q,hC,hq⟩ := book_actual_native_coupling_chart_continuous_polynomial_family β α hα hc z₀ b J hJ hΩ
  let q₀ : F→MvPolynomial I ℝ := U.piecewise q 0
  have hD (y : F) : (q₀ y).totalDegree≤n-J.card := by
    by_cases hy : y∈U
    · rw [show q₀ y=q y from Set.piecewise_eq_of_mem U q 0 hy]
      exact (hq y hy).1
    · rw [show q₀ y=0 from Set.piecewise_eq_of_notMem U q 0 hy,MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  have hM (g : I→₀ℕ) : Measurable (fun y => (q₀ y).coeff g) := by
    have h := ContinuousOn.measurable_piecewise (hC g) (continuousOn_const (c:=0))
      (chartAt F z₀).open_target.measurableSet
    have he : (fun y => (q₀ y).coeff g)=U.piecewise (fun y => (q y).coeff g) 0 := by
      funext y
      by_cases hy : y∈U <;> simp [q₀,Set.piecewise,hy]
    rwa [he]
  have hE (g : I→₀ℕ) (_hg : g∈bookVectorDegreeIndices (n-J.card)) :
      Integrable (fun y => (q₀ y).coeff g) m := by
    have hf : ContinuousOn (fun y => (q₀ y).coeff g) K := by
      apply ((hC g).mono hKU).congr
      intro y hy
      change (q₀ y).coeff g=(q y).coeff g
      rw [show q₀ y=q y from Set.piecewise_eq_of_mem U q 0 (hKU hy)]
    exact (ContinuousOn.integrableOn_compact hK hf).mono_set hSK
  have heq (y : F) (hy : y∈S) (t : Y) (ht : t∈V) :
      Real.sqrt (LinearMap.BilinForm.toMatrix b
        (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,t)))).det=
        MvPolynomial.eval t (q₀ y) := by
    have hyU := hKU (hSK hy)
    rw [show q₀ y=q y from Set.piecewise_eq_of_mem U q 0 hyU]
    exact (hq y hyU).2 ⟨t,ht⟩
  have hNonnegAt (t : Y) (ht : t∈V) : ∀ᵐ y ∂m,0≤MvPolynomial.eval t (q₀ y) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    rw [←heq y hy t ht]
    exact Real.sqrt_nonneg _
  have hNonneg : ∀ᵐ t ∂l,∀ᵐ y ∂m,0≤MvPolynomial.eval t (q₀ y) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with t ht using hNonnegAt t ht
  have hF := ENNReal.continuous_ofReal.measurable.comp
    (book_actual_mv_poly_family_measurable_eval q₀ (n-J.card) hD hM)
  obtain ⟨Q,hQ,hInt,_,hL⟩ := book_actual_product_multivariate_polynomial_marginal m l (n-J.card)
    q₀ (ae_of_all _ hD) hE hF hNonneg
  have hMem : ∀ᵐ p ∂m.prod l,p∈S×ˢ V := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod isOpen_ball.measurableSet)]
    filter_upwards [ae_restrict_mem hS] with y hy
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with t ht
    exact ⟨hy,ht⟩
  have hR : (m.prod l).withDensity a=(m.prod l).withDensity
      (fun p : H => ENNReal.ofReal (MvPolynomial.eval p.2 (q₀ p.1))) := by
    apply withDensity_congr_ae
    filter_upwards [hMem] with p hp
    exact congrArg ENNReal.ofReal (heq p.1 hp.1 p.2 hp.2)
  have hPos (t : Y) (ht : t∈V) : 0≤MvPolynomial.eval t Q := by
    rw [←hInt t]
    exact integral_nonneg_of_ae (hNonnegAt t ht)
  exact ⟨Q,hQ,hPos,(congrArg (Measure.map (Prod.snd : H→Y)) hR).trans hL⟩

#print axioms book_actual_coupling_chart_vector_polynomial_marginal
end CannasHarness.Smooth.Ch30BookCircle
