import CannasHarness.Chapter27ActualFixedHessianSignedChart
import CannasHarness.Chapter27ActualRealMomentCriticalFixedClosure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold InnerProductSpace

namespace CannasHarness.Smooth.Ch27ActualRealMorse
open Ch27ActualRealClosureCritical Ch27ClosedLiftLattice Ch27ActualClosureTorus
open Ch27GeneralConvexity Ch27IntegerSubtorus Ch27NativeMomentRegularity
open Ch27MorseFixed Ch27MorseGenerator Ch27OriginalSignedNormal Ch27HaarNormal
open Ch27InvariantMetric Ch27MetricCopy Ch27HaarNormalSpectrum
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {I : Type*} [Fintype I] {E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A genuine native chart with the stated critical slice and signed
quadratic normal form for f itself. The signed spaces are finite
dimensional and neither dimension is one. No chart or signature is
supplied when this predicate is proved for original moment heights. -/
def HasNativeSignedCriticalChart (f : M → ℝ) (p : M) : Prop :=
  ∃ (F : Submodule ℝ E) (Wm Wp : Type)
    (am : NormedAddCommGroup Wm) (ap : NormedAddCommGroup Wp),
    letI := am
    letI := ap
    ∃ (sm : NormedSpace ℝ Wm) (sp : NormedSpace ℝ Wp),
      letI := sm
      letI := sp
      FiniteDimensional ℝ Wm ∧ FiniteDimensional ℝ Wp ∧
      Module.finrank ℝ Wm ≠ 1 ∧ Module.finrank ℝ Wp ≠ 1 ∧
      ∃ e : OpenPartialHomeomorph M (F × (Wm × Wp)),
        p ∈ e.source ∧ e p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × (Wm × Wp)) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ,F × (Wm × Wp)) 𝓘(ℝ,E) ∞ e.symm e.target ∧
        (∀ q ∈ e.source, f q = f p + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2) ∧
        ∀ q ∈ e.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f q = 0 ↔ (e q).2.1 = 0 ∧ (e q).2.2 = 0

/-- The literal scalar of any real vector in the original torus Lie algebra:
its actual little-group closure is a finite-dimensional torus image,
its true coordinate Hessian is computed using that action, and the
same Hessian supplies the signed normal form. Neither rationality,
a saturated integer parametrization nor a sign witness is a premise. -/
theorem actual_original_real_moment_same_hessian_signed_data :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        ∃ (x : I → ℝ) (n : ℕ) (k : Fin n → I → ℤ) (Y : CircleProductModel (Fin n)),
          actualNativePeriodizationJet x=X ∧
          range (integerTorusHom (fun i j => k j i)) =
            closure (range (fun t : ℝ => actualTorusPeriodization (t • x))) ∧
          integerMatrixCLM (fun i j => k j i) Y=X ∧
          (letI := standardCircleProductChartedSpace (Fin n)
           letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
             standardCircleProductLieGroup (Fin n)
           let A : I → Fin n → ℤ := fun i j => k j i
           let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
           let μ' := fun q => integerTransposeCovector A (μ q)
           ∃ (hp : ∀ g : Fin n → Circle, ψ'.action g p=p) (e : OpenPartialHomeomorph M E),
             (∀ q : M, μ' q Y = μ q X) ∧
             ActualFixedHessianChart ψ' μ' Y p hp e ∧ OriginalCircleSignedNormalForm ψ' μ' Y p hp e) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨x,n,k,Y,hx,hRange,hY,hEval,hCrit,hμ'⟩ :=
    actual_original_real_moment_critical_iff_parameter_torus_fixed ψ w μ hμ X
  letI := standardCircleProductChartedSpace (Fin n)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
    standardCircleProductLieGroup (Fin n)
  let A : I → Fin n → ℤ := fun i j => k j i
  let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  let μ' := fun q => integerTransposeCovector A (μ q)
  have hF : (fun q : M => μ' q Y) = fun q : M => μ q X := funext hEval
  have hL (q : M) : q ∈ momentCriticalSet (E := E) μ' Y ↔ ∀ g : Fin n → Circle, ψ'.action g q=q := by
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M => μ' q Y) q = 0 ↔ _
    rw [hF]
    exact hCrit q
  have hp' : p ∈ momentCriticalSet (E := E) μ' Y := by
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M => μ' q Y) p = 0
    rw [hF]
    exact hp
  obtain ⟨e,he⟩ := actual_fixed_hessian_chart_of_critical_fixed ψ' w μ' hμ' Y hL p hp'
  exact ⟨x,n,k,Y,hx,hRange,hY,(hL p).mp hp',e,hEval,he,
    actual_signed_normal_form_of_fixed_hessian_chart ψ' w μ' hμ' Y p ((hL p).mp hp') e he⟩

/-- At every genuine critical point of ANY original real moment height,
construct the actual smooth signed quadratic coordinates in the
unchanged original manifold, with neither signed index equal to one. -/
theorem actual_original_real_moment_has_native_signed_critical_chart :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        HasNativeSignedCriticalChart (E := E) (fun q => μ q X) p := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨_x,n,k,Y,_hx,_hRange,_hY,hFix,c,hEval,_hc,hN⟩ :=
    actual_original_real_moment_same_hessian_signed_data ψ w μ hμ X p hp
  letI := standardCircleProductChartedSpace (Fin n)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
    standardCircleProductLieGroup (Fin n)
  let A : I → Fin n → ℤ := fun i j => k j i
  let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  let μ' := fun q => integerTransposeCovector A (μ q)
  let R := fixedTangentRepresentation ψ' p hFix
  let hR := (fixedTangentRepresentation_contMDiff ψ' p hFix).continuous
  let B := fderiv ℝ (fderiv ℝ (fun y => μ' (c.symm y) Y)) 0
  let g := actualHaarMetric R hR
  obtain ⟨_hQuad,hB,_hSplit,_hm,_hp,hNm,hNp,e,hpe,he0,_hs,he,hei,hFormula,hC⟩ := hN
  let Wm := MetricCopy (actualNegativeSquareMetric g B hB)
  let Wp := MetricCopy (actualPositiveSquareMetric g B hB)
  refine ⟨fixedVectorSubspace R,Wm,Wp,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hNm,hNp,e,hpe,he0,he,hei,?_,?_⟩
  · intro q hq
    change μ q X = μ p X + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2
    rw [← hEval q,← hEval p]
    exact hFormula q hq
  · intro q hq
    have hF : (fun q : M => μ' q Y) = fun q : M => μ q X := funext hEval
    rw [← hF]
    exact hC q hq

#print axioms actual_original_real_moment_same_hessian_signed_data
#print axioms actual_original_real_moment_has_native_signed_critical_chart
end CannasHarness.Smooth.Ch27ActualRealMorse
