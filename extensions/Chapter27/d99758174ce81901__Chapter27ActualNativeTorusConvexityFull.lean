import CannasHarness.Chapter27ActualNativeTorusConvexityAB
import CannasHarness.Chapter27ActualDenseFullTorusDirections
import CannasHarness.Chapter27ActualFixedMomentFiniteAndExtrema
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27NativeMomentRegularity Ch27ActualRealClosureCritical Ch27ActualRegularLeaf Ch27GeneralConvexity
open Ch27MorseFixed Ch27ActualClosureTorus Ch27ClosedLiftLattice Ch27ActualLatticeCensor
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Original item (3) of Cannas 27.1: the actual original moment range
IS the convex hull of the actual whole-torus fixed-point image. The
separating covector is perturbed within an actual strict open region
to an actual full-flow direction. This uses no supplied dense flow,
finite fixed list, effective action, or abstract polytope comparison. -/
theorem actual_original_native_torus_fixed_moment_hull (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → range μ = convexHull ℝ (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}) := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  let D := CircleProductModel I
  let F := μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}
  let C := convexHull ℝ F
  have hF : F.Finite := actual_original_full_fixed_moment_image_finite ψ w μ hμ
  have hCv : Convex ℝ (range μ) := (actual_original_native_torus_A_and_B I ψ w μ hμ).2
  apply Subset.antisymm
  · rintro η ⟨p,rfl⟩
    by_contra hOut
    have hOut' : μ p∉C := hOut
    obtain ⟨ℓ,a,hℓ,hℓp⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ F) (hF.isClosed_convexHull ℝ) hOut'
    obtain ⟨X,hX⟩ := actual_native_dual_multiplier_evaluation (D := D) ℓ
    let J : (I → ℝ) →L[ℝ] D := actualNativePeriodizationJet
    obtain ⟨x,hx⟩ := (actual_native_periodization_jet_bijective (I := I)).2 X
    let W : Set (I → ℝ) := ⋂ v∈F, {t : I → ℝ | v (J t)<μ p (J t)}
    have hW : IsOpen W := hF.isOpen_biInter (fun v _ =>
      isOpen_lt (v.continuous.comp J.continuous) ((μ p).continuous.comp J.continuous))
    have hxW : x∈W := by
      refine mem_iInter.mpr (fun v => mem_iInter.mpr fun hv => ?_)
      have hStrict := (hℓ v (subset_convexHull ℝ F hv)).trans hℓp
      change v (J x) < μ p (J x)
      rw [show J x=X from hx,← hX v,← hX (μ p)]
      exact hStrict
    obtain ⟨t,htW,htInd⟩ := (actual_lattice_independent_torus_directions_dense (I := I)).inter_open_nonempty
      W hW ⟨x,hxW⟩
    let Y := J t
    let f : M → ℝ := fun q => μ q Y
    have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
    obtain ⟨q,_hq,hMax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
    have hD := actual_native_global_maximum_critical f hf q (fun r => hMax (mem_univ r))
    have hZero := (moment_component_critical_iff ψ w μ hμ Y q).mp hD
    have hWhole : (originalRealOneParameterClosure t : Set (I → Circle))=univ := by
      rw [actual_real_line_closure_carrier,
        dense_iff_closure_eq.mp (actual_lattice_independent_real_flow_dense t htInd)]
    have hFix (g : I → Circle) : ψ.action g q=q :=
      (actual_native_infinitesimal_zero_iff_real_closure_fixes ψ q t).mp hZero g
        (show g∈(originalRealOneParameterClosure t : Set (I → Circle)) from hWhole.symm ▸ mem_univ g)
    have hqF : μ q∈F := ⟨q,hFix,rfl⟩
    have hqLess : f q<f p := mem_iInter.mp (mem_iInter.mp htW (μ q)) hqF
    exact (not_lt.mpr (hMax (mem_univ p))) hqLess
  · apply convexHull_min _ hCv
    intro η hη
    obtain ⟨q,_hq,hqμ⟩ := hη
    exact ⟨q,hqμ⟩

/-- The full ORIGINAL numbered Theorem 27.1 (Atiyah/Guillemin–Sternberg),
for actual finite product native tori on compact connected
finite-dimensional symplectic manifolds. All three original
clauses appear together: connected attained levels, convex range,
and that range equals the convex hull of its actual whole-torus
fixed-point images. No effectivity premise is added. -/
theorem actual_original_native_torus_convexity_theorem_27_1 (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ ξ ∈ range μ, IsConnected (μ ⁻¹' ({ξ} : Set _))) ∧
      Convex ℝ (range μ) ∧ range μ = convexHull ℝ (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  exact ⟨actual_original_native_torus_moment_fibres_connected I ψ w μ hμ,
    (actual_original_native_torus_A_and_B I ψ w μ hμ).2,
    actual_original_native_torus_fixed_moment_hull I ψ w μ hμ⟩

#print axioms actual_original_native_torus_fixed_moment_hull
#print axioms actual_original_native_torus_convexity_theorem_27_1
end CannasHarness.Smooth.Ch27HigherRank
