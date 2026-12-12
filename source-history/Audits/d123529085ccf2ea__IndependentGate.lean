import CannasHarness.Chapter27ActualRealMomentSignedNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch27ActualRealMorse.Raw
open Ch27MorseGenerator Ch27MorseFixed Ch27IntegerSubtorus Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28CompactFixedTangentAverage

section Original
variable {I : Type*} [Fintype I] {E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Only the original native moment assumptions, with no rationality,
rank-positive, Hessian, or manifold chart hypothesis. -/
theorem original_literal_native_chart :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        HasNativeSignedCriticalChart (E := E) (fun q => μ q X) p :=
  actual_original_real_moment_has_native_signed_critical_chart

/-- Actual zero direction, not conditional on a nonzero or rational jet. -/
theorem original_zero_direction :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
        HasNativeSignedCriticalChart (E := E) (fun q => μ q 0) p := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p
  apply actual_original_real_moment_has_native_signed_critical_chart ψ w μ hμ 0 p
  have h : (fun q : M => μ q 0) = fun _ => (0 : ℝ) := funext fun q => (μ q).map_zero
  rw [h]
  exact mfderiv_const (c := (0 : ℝ))

/-- No pullback Hessian witness: the true original inverse-chart fderiv
kernel is literally the subspace that cuts out true original critical
points in that original smooth open chart. -/
theorem original_same_literal_kernel_and_critical_set :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        ∃ (F : Submodule ℝ E) (e : OpenPartialHomeomorph M E),
          p ∈ e.source ∧ e p = 0 ∧
          (∀ q ∈ e.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q=0 ↔ e q∈F) ∧
          (∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔ u∈F) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨_x,n,k,Y,_hx,_hr,_hY,hFix,e,hEval,he,_hSigned⟩ :=
    actual_original_real_moment_same_hessian_signed_data ψ w μ hμ X p hp
  letI := standardCircleProductChartedSpace (Fin n)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
    standardCircleProductLieGroup (Fin n)
  let A : I → Fin n → ℤ := fun i j => k j i
  let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  let μ' := fun q => integerTransposeCovector A (μ q)
  let F : Submodule ℝ E := fixedVectorSubspace (fixedTangentRepresentation ψ' p hFix)
  refine ⟨F,e,he.mem_source,he.center,?_,?_⟩
  · intro q hq
    have hF : (fun q : M => μ' q Y) = fun q : M => μ q X := funext hEval
    rw [← hF]
    exact he.critical_slice q hq
  · intro u
    have hF : (fun y : E => μ' (e.symm y) Y) = fun y : E => μ (e.symm y) X :=
      funext fun y => hEval (e.symm y)
    rw [← hF]
    exact he.hessian_kernel u

/-- The output chart is an actual restriction of the original scalar and
its native critical fibre; in particular any critical point in its source
has the same exact scalar value as the distinguished point. -/
theorem literal_nearby_critical_heights :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        ∃ U : Set M, IsOpen U ∧ p∈U ∧
         ∀ q∈U, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q=0 → μ q X=μ p X := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨_F,_Vm,_Vp,_am,_ap,_sm,_sp,_dm,_dp,_hm,_hpp,e,he,_h0,_he,_hi,hQ,hC⟩ :=
    actual_original_real_moment_has_native_signed_critical_chart ψ w μ hμ X p hp
  refine ⟨e.source,e.open_source,he,?_⟩
  intro q hq h0
  obtain ⟨hm,hp'⟩ := (hC q hq).mp h0
  simpa only [hm,hp',norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] using hQ q hq

#print axioms original_literal_native_chart
#print axioms original_zero_direction
#print axioms original_same_literal_kernel_and_critical_set
#print axioms literal_nearby_critical_heights
end Original
end CannasHarness.Smooth.Ch27ActualRealMorse.Raw
