import CannasHarness.Chapter27ActualRealMomentCriticalFixedClosure
import CannasHarness.Chapter28CompactFixedBochnerChart
import CannasHarness.Chapter27ActualFixedLocusCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRealClosureCritical
open Ch27ClosedLiftLattice Ch27ActualClosureTorus Ch27GeneralConvexity Ch27IntegerSubtorus
open Ch27NativeMomentRegularity Ch27MorseFixed
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28CompactFixedBochnerChart
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {I : Type*} [Fintype I] {E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Actual original native equivariant chart of the genuine critical
locus of an arbitrary real torus moment height. The fixed tangent
linear model is computed from the actual native compact closure action,
not an independently chosen representation. The chart is a smooth
open partial homeomorphism in the unchanged original manifold.
Hessian nondegeneracy and a quadratic normal form are separate. -/
theorem actual_original_real_moment_critical_equivariant_chart :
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
          (∀ q : M, integerTransposeCovector (fun i j => k j i) (μ q) Y=μ q X) ∧
          (letI := standardCircleProductChartedSpace (Fin n)
           letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
             standardCircleProductLieGroup (Fin n)
           let ψ' := restrictedAction ψ
             (integerTorusHom (fun i j => k j i)) (integerTorusHom_smooth (fun i j => k j i))
           ∃ hp : ∀ g : Fin n → Circle, ψ'.action g p=p,
           ∃ c : OpenPartialHomeomorph M E, p∈c.source ∧ c p=0 ∧
             ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source ∧
             ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target ∧
             (∀ (g : Fin n → Circle) (q : M), ψ'.action g q∈c.source ↔ q∈c.source) ∧
             (∀ (g : Fin n → Circle) (q : M), q∈c.source →
               c (ψ'.action g q)=fixedTangentRepresentation ψ' p hp g (c q)) ∧
             ∀ q∈c.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q=0 ↔
               c q∈fixedVectorSubspace (fixedTangentRepresentation ψ' p hp)) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨x,n,k,Y,hx,hRange,hY,hEval,hCrit,_hμ'⟩ :=
    actual_original_real_moment_critical_iff_parameter_torus_fixed ψ w μ hμ X
  letI := standardCircleProductChartedSpace (Fin n)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin n)) ∞ (Fin n → Circle) :=
    standardCircleProductLieGroup (Fin n)
  let A : I → Fin n → ℤ := fun i j => k j i
  let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  have hp' : ∀ g : Fin n → Circle, ψ'.action g p=p := (hCrit p).mp hp
  obtain ⟨c,hpc,_hSource,hc0,hc,hci,hInv,hEq,_hA,_hJet⟩ :=
    exists_original_smooth_equivariant_chart ψ' p hp'
  refine ⟨x,n,k,Y,hx,hRange,hY,hEval,hp',c,hpc,hc0,hc,hci,hInv,hEq,?_⟩
  intro q hq
  constructor
  · intro hd g
    have hqFix : ψ'.action g q=q := (hCrit q).mp hd g
    exact ((congrArg c hqFix).symm.trans (hEq g q hq)).symm
  · intro hqFix
    apply (hCrit q).mpr
    intro g
    change ψ'.action g q=q
    apply c.injOn ((hInv g q).mpr hq) hq
    exact (hEq g q hq).trans (hqFix g)

/-- A directly usable open ambient linear model of the ENTIRE native
critical locus near its chosen point, preserving the inherited topology. -/
theorem actual_original_real_critical_locus_has_open_linear_model :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        ∃ (F : Submodule ℝ E) (c : OpenPartialHomeomorph M E),
          p∈c.source ∧ c p=0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target ∧
          ∀ q∈c.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q=0 ↔ c q∈F := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X p hp
  obtain ⟨_x,_n,_k,_Y,_hx,_hR,_hY,_hE,_hp',c,hpc,hc0,hc,hci,_hInv,_hEquiv,hCrit⟩ :=
    actual_original_real_moment_critical_equivariant_chart ψ w μ hμ X p hp
  exact ⟨_,c,hpc,hc0,hc,hci,hCrit⟩

#print axioms actual_original_real_moment_critical_equivariant_chart
#print axioms actual_original_real_critical_locus_has_open_linear_model
end CannasHarness.Smooth.Ch27ActualRealClosureCritical
