import CannasHarness.Chapter27ActualNativeLeafLagrange
import CannasHarness.Chapter27ActualConstraintSignedAxisRank
import CannasHarness.Chapter27ActualRealMomentSignedNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold InnerProductSpace

namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27ActualRealMorse Ch27IntegerSubtorus Ch27GeneralConvexity Ch27OriginalInvariantHessian
open Ch27MorseFixed Ch27MorseGenerator Ch27InvariantMetric Ch27MetricCopy Ch27HaarNormalSpectrum
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {E : Type} {Y M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The actual ambient signed chart for a true constrained height, with
the exact derived constraint rank along its zero-normal coordinate
axis, and the same signed quadratic function on the actual constraint
level. This is data for the next partial implicit coordinate change,
not yet itself a chart of the constraint fibre. -/
def HasNativeConstrainedSignedCriticalChart (P : M → Y) (f : M → ℝ) (p : M) : Prop :=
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
        Surjective ((fderiv ℝ (P ∘ e.symm) 0).comp (ContinuousLinearMap.inl ℝ F (Wm × Wp))) ∧
        ∀ q ∈ e.source, P q=P p → f q = f p + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2

variable {I J : Type*} [Fintype I] [Fintype J]

/-- In a genuine regular lower moment constraint, ORIGINAL restricted
criticality gives the signed model of the ORIGINAL height on that level.
Actual projected rank along the *unchanged* normal-form base directions
follows from Bochner coordinates, Haar averaging, and a genuine
derivative through the same critical slice. No fibre atlas or
symplecticity of the projected level is an input. -/
theorem actual_original_lower_leaf_signed_axis :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        let P := fun q => integerTransposeCovector A (μ q)
        let D : E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) :=
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p
        let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p
        Surjective D → (∀ u : E, D u=0 → B u=0) →
        HasNativeConstrainedSignedCriticalChart (E := E) P (fun q => μ q X) p := by
  letI := standardCircleProductChartedSpace I
  intro A ψ w μ hμ X p P D B hD hC
  have hP := actual_lower_moment_contMDiff A μ hμ.smooth
  obtain ⟨Y₀,hAdj,hConst⟩ := (actual_original_lower_leaf_lagrange A μ hμ.smooth X p hD).mp hC
  let X₀ := X-integerMatrixCLM A Y₀
  obtain ⟨_x,n,k,Z,_hx,_hr,_hZ,hFix,c,hEval,hChart,hSigned⟩ :=
    actual_original_real_moment_same_hessian_signed_data ψ w μ hμ X₀ p hAdj
  letI := standardCircleProductChartedSpace (Fin n)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
    standardCircleProductLieGroup (Fin n)
  let K : I → Fin n → ℤ := fun i j => k j i
  let ψ' := restrictedAction ψ (integerTorusHom K) (integerTorusHom_smooth K)
  let μ' := fun q => integerTransposeCovector K (μ q)
  let R := fixedTangentRepresentation ψ' p hFix
  let F := fixedVectorSubspace R
  let hR := (fixedTangentRepresentation_contMDiff ψ' p hFix).continuous
  let H := fderiv ℝ (fderiv ℝ (fun y => μ' (c.symm y) Z)) 0
  let g := actualHaarMetric R hR
  obtain ⟨_hQuad,hH,_hSplit,_hm,_hp,hNm,hNp,e,hpe,he0,_hs,he,hei,hFormula,hSlice⟩ := hSigned
  let Wm := MetricCopy (actualNegativeSquareMetric g H hH)
  let Wp := MetricCopy (actualPositiveSquareMetric g H hH)
  have hInv (a : Fin n → Circle) (q : M) : P (ψ'.action a q)=P q := by
    apply ContinuousLinearMap.ext
    intro v
    change μ (ψ.action (integerTorusHom K a) q) (integerMatrixCLM A v) = μ q (integerMatrixCLM A v)
    exact original_component_invariant ψ w μ hμ (integerTorusHom K a) q (integerMatrixCLM A v)
  have hFixedRank :=
    actual_invariant_constraint_fderiv_surj_on_fixed_chart ψ' μ' Z p hFix c hChart P hP hInv hD
  have hSlice' (q : M) (hq : q∈e.source) :
      q∈momentCriticalSet (E := E) μ' Z ↔ (e q).2=0 :=
    (hSlice q hq).trans ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  have hAxis := actual_constraint_rank_transfers_through_critical_slice P hP
    (momentCriticalSet (E := E) μ' Z) p c e hChart.mem_source hChart.center hpe he0
    hChart.smooth_inverse he hei F hChart.critical_slice hSlice' hFixedRank
  refine ⟨F,Wm,Wp,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hNm,hNp,e,hpe,he0,he,hei,hAxis,?_⟩
  intro q hq hqp
  have hForm : μ q X₀ = μ p X₀ + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2 := by
    rw [← hEval q,← hEval p]
    exact hFormula q hq
  change μ q X = μ p X + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2
  have hDiff : μ q X-μ p X=μ q X₀-μ p X₀ := hConst q hqp
  linarith

#print axioms actual_original_lower_leaf_signed_axis
end CannasHarness.Smooth.Ch27ActualRegularLeaf
