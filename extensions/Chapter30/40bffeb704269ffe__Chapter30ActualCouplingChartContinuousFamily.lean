import CannasHarness.Chapter30ActualCouplingChartAffineMatrix
import CannasHarness.Chapter30ActualCouplingPolynomialCoefficientContinuity

/-! The actual inverse chart gives one explicit family of
positive polynomials with continuous real coefficients in the
level-chart parameter, not unrelated pointwise polynomial choices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric TopologicalSpace Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback Ch16LocalExteriorCalculus

variable {I F Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {c : ℝ}
local notation "Y" => I→ℝ
local notation "H" => F×Y
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB

private theorem native_coupling_matrix_entry_continuousOn
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : X→E [⋀^Fin 2]→L[ℝ]ℝ) (S : Set X) (hA : ContinuousOn A S) (u v : E) :
    ContinuousOn (fun x => bookNativeCouplingTensorBilin (A x) u v) S := by
  have hE : Continuous (fun T : E [⋀^Fin 2]→L[ℝ]ℝ => T ![u,v]) := continuous_eval_const _
  have h := hE.comp_continuousOn hA
  simpa only [Function.comp_def,book_native_coupling_tensor_bilin_eval] using h

/-- An actual family of positive top coefficients on the native
product chart. The degree bound and positivity hold on the whole
physical moment ball, while coefficient continuity is retained
on the whole original native level-chart target. -/
theorem book_actual_native_coupling_chart_continuous_polynomial_family {n : ℕ}
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z₀ : Z) (b : Basis (PairIndex n) ℝ H)
    (J : Finset (PairIndex n)) (hJ : ∀ j∈J,(b j).1=0)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsSymplectic) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
    ∃ q : F→MvPolynomial I ℝ,NativeVectorCoeffContinuousOn q (chartAt F z₀).target ∧
      ∀ y∈(chartAt F z₀).target,(q y).totalDegree≤n-J.card ∧
        ∀ t : VB,Real.sqrt (LinearMap.BilinForm.toMatrix b
          (bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(t:Y))))).det=
          MvPolynomial.eval (t:Y) (q y) := by
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let U := (chartAt F z₀).target
  let B := bookNativeCouplingChartAffineBase Ω z₀ t₀
  let C := bookNativeCouplingChartAffineCurvature α z₀
  let q : F→MvPolynomial I ℝ := fun y => bookPositivePairedVectorPolynomial (B y) (C y) b
  have hTar : (chartAt H (z₀,t₀)).target=U×ˢ(VB:Set Y) := by
    change (chartAt H (z₀,t₀)).symm.source=U×ˢ(VB:Set Y)
    rw [←actual_book_native_split_moment_chart_eq_canonical z₀ t₀]
    exact actual_book_native_split_chart_source VB z₀ t₀
  have hBT : ContinuousOn (fun y : F => Form.inChart Ω (z₀,t₀) (y,0)) U := by
    let j : F→H := fun y => (y,0)
    have hJ' : MapsTo j U (chartAt H (z₀,t₀)).target := by
      rw [hTar]
      exact fun y hy => ⟨hy,Metric.mem_ball_self hc⟩
    exact ((hΩ.1 (z₀,t₀)).continuousOn).comp (continuous_id.prodMk continuous_const).continuousOn hJ'
  have hB (p r : PairIndex n) : ContinuousOn (fun y => B y (b p) (b r)) U :=
    native_coupling_matrix_entry_continuousOn _ U hBT _ _
  have hC (i : I) (p r : PairIndex n) : ContinuousOn (fun y => C y i (b p) (b r)) U := by
    let a := Form.exteriorDerivative (α i)
    have hA : ContinuousOn (Form.inChart a z₀) U :=
      (exteriorDerivative_isSmooth (α i) (hα i) z₀).continuousOn
    have he := native_coupling_matrix_entry_continuousOn _ U hA (b p).1 (b r).1
    apply he.congr
    intro y _
    symm
    change bookNativeCouplingTensorBilin (E:=F) (Form.inChart a z₀ y) (b p).1 (b r).1=
      bookNativeCouplingChartAffineCurvature α z₀ y i (b p) (b r)
    rw [bookNativeCouplingChartAffineCurvature,book_native_coupling_tensor_bilin_eval,
      book_native_coupling_tensor_bilin_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hSkB (y : F) (u v : H) : B y u v= -B y v u :=
    book_native_coupling_tensor_bilin_skew (E:=H) (Form.inChart Ω (z₀,t₀) (y,0)) u v
  have hSkC (y : F) (i : I) (u v : H) : C y i u v= -C y i v u :=
    book_native_coupling_tensor_bilin_skew (E:=H)
      ((Form.inChart (Form.exteriorDerivative (α i)) z₀ y).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ F Y)) u v
  have hAff (y : F) (hy : y∈U) (t : VB) :
      bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(t:Y)))=
        bookVectorAffineBilin (B y) (C y) (t:Y) :=
    actual_book_native_coupling_chart_affine_bilin β α hα hc z₀ y hy t
  have hND (y : F) (hy : y∈U) (x : Y) (hx : x∈ball 0 c) (u : H)
      (hu : ∀ v : H,bookVectorAffineBilin (B y) (C y) x u v=0) : u=0 := by
    let t : VB := ⟨x,hx⟩
    let z := (chartAt F z₀).symm y
    let L : H≃L[ℝ]H := (actualNativeLevelChartInvDerivativeEquiv z₀ y hy).prodCongr
        (ContinuousLinearEquiv.refl ℝ Y)
    have hW : Form.inChart Ω (z₀,t₀) (y,x)=(Ω (z,t)).compContinuousLinearMap (L : H→L[ℝ]H) := by
      rw [←show (t:Y)=x from rfl,actual_book_native_coupling_chart_pullback_at Ω z₀ t₀ t y hy]
      rw [←actual_native_level_chart_inv_derivative_equiv_eq z₀ y hy]
      rfl
    apply L.injective
    rw [map_zero]
    apply book_actual_coupling_tensor_nondegenerate (E:=H) Ω hΩ.2.2 (z,t) (L u)
    intro v
    obtain ⟨w,rfl⟩ := L.surjective v
    have hEval := congrArg (fun T : LinearMap.BilinForm ℝ H => T u w) (hAff y hy t)
    change bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,x)) u w=_
      at hEval
    rw [hW,book_native_coupling_tensor_bilin_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply] at hEval
    rw [book_native_coupling_tensor_bilin_eval]
    let T : H [⋀^Fin 2]→L[ℝ]ℝ := Ω (z,t)
    change T (fun j : Fin 2 => L (![u,w] j))=bookVectorAffineBilin (B y) (C y) x u w at hEval
    change T ![L u,L w]=0
    have hm : (fun j : Fin 2 => L (![u,w] j))=![L u,L w] := by funext j; fin_cases j <;> rfl
    exact (congrArg T hm).symm.trans (hEval.trans (hu w))
  have hZero : (0:Y)∈ball 0 c := Metric.mem_ball_self hc
  have hNZ (y : F) (hy : y∈U) : MvPolynomial.eval 0 (bookNormalizedPairedVectorPolynomial (B y) (C y) b)≠0 := by
    rw [book_normalized_paired_vector_eval]
    exact (book_normalized_paired_volume_sqrt_det _ b
      (book_vector_affine_bilin_skew (B y) (C y) (hSkB y) (hSkC y) 0)
      (hND y hy 0 hZero)).2
  have hCoeffs : NativeVectorCoeffContinuousOn q U :=
    book_native_vector_positive_coefficient_continuousOn B C (fun _ => b) U hB hC hNZ
  refine ⟨q,hCoeffs,?_⟩
  intro y hy
  let z := (chartAt F z₀).symm y
  let L : H→L[ℝ]H := (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm y).prodMap
    (ContinuousLinearMap.id ℝ Y)
  have hL (p : PairIndex n) (hp : p∈J) : (L (b p)).1=0 := by
    change (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm y) (b p).1=0
    rw [hJ p hp,map_zero]
  have hB' (p : PairIndex n) (hp : p∈J) (r : PairIndex n) (hr : r∈J) : B y (b p) (b r)=0 := by
    change bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(t₀:Y))) (b p) (b r)=0
    rw [actual_book_native_coupling_chart_pullback_at Ω z₀ t₀ t₀ y hy,book_native_coupling_tensor_bilin_eval,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have he : (fun j : Fin 2 => L (![b p,b r] j))=![L (b p),L (b r)] := by funext j; fin_cases j <;> rfl
    let T : H [⋀^Fin 2]→L[ℝ]ℝ := Ω (z,t₀)
    change T (fun j : Fin 2 => L (![b p,b r] j))=0
    rw [he,←book_native_coupling_tensor_bilin_eval (E:=H)]
    exact book_actual_vector_coupling_vertical_pair_zero β α hα z t₀ _ _ (hL p hp) (hL r hr)
  have hC' (i : I) (p r : PairIndex n) (h : p∈J ∨ r∈J) : C y i (b p) (b r)=0 := by
    change bookNativeCouplingChartAffineCurvature α z₀ y i (b p) (b r)=0
    rw [actual_book_native_coupling_chart_curvature_apply]
    exact book_actual_vector_horizontal_curvature_zero α i z (L (b p)) (L (b r)) (h.imp (hL p) (hL r))
  refine ⟨book_positive_paired_vector_vertical_degree (B y) (C y) b J hB' hC',?_⟩
  intro t
  rw [hAff y hy t]
  exact book_nondegenerate_vector_affine_pencil_density_polynomial (B y) (C y) b
    (hSkB y) (hSkC y) (ball 0 c) ((convex_ball (0:Y) c).isPreconnected) hZero
    (hND y hy) (t:Y) t.2

#print axioms book_actual_native_coupling_chart_continuous_polynomial_family
end CannasHarness.Smooth.Ch30BookCircle
