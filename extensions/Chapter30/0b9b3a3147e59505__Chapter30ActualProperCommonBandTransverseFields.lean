import CannasHarness.Chapter30ActualCompactTransverseMomentSection
import CannasHarness.Chapter30ActualProperRegularMomentBand
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! One genuine common transverse cutoff for every fixed target
direction, with actual compact support in the original proper
moment band and exact derivative throughout the original manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A proper original moment has a single genuine common bump on a
regular compact band, independent of the requested constant target
direction. The true native fields are constructed, not supplied. -/
theorem actual_proper_common_band_compact_transverse_fields
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ) (hProper : IsProperMap μ)
    (a : F) (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ) :
    ∃ c : ContDiffBump a,
      ∀ η : F, ∃ V : SmoothVectorField E M,
        (∀ p, (mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η) ∧
        closure {p | V.atPoint p≠0}⊆μ ⁻¹' Metric.closedBall a c.rOut ∧
        IsCompact (closure {p | V.atPoint p≠0}) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r,hr,_hwin,hK,_ho,hReg⟩ :=
    actual_native_proper_regular_moment_buffered_band μ hμ hProper a ha
  let c : ContDiffBump a := ⟨r,2*r,hr,by linarith⟩
  let K := μ ⁻¹' Metric.closedBall a c.rOut
  let b : M→ℝ := c ∘ μ
  have hb : ContMDiff IE IR ∞ b := c.contDiff.contMDiff.comp hμ
  have hKclosed : IsClosed K := Metric.isClosed_closedBall.preimage hμ.continuous
  have hSupp : tsupport b⊆K := by
    apply closure_minimal _ hKclosed
    intro p hp
    have hpc : μ p∈support c := hp
    have ht : μ p∈tsupport c := subset_closure hpc
    rwa [c.tsupport_eq] at ht
  refine ⟨c,fun η => ?_⟩
  obtain ⟨W,N,hW,hKW,hN,hD⟩ :=
    actual_native_compact_regular_set_transverse_moment_section μ hμ K hK η hReg
  let V : SmoothVectorField E M :=
    ⟨fun p => b p • N p,(hb.contMDiffOn (s:=W)).smul_section_of_tsupport hW (hSupp.trans hKW) hN⟩
  have hDer (p : M) : (mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η := by
    let D : E→L[ℝ]F := mfderiv IE IF μ p
    let Np : E := N p
    change D (b p • Np)=b p • η
    rw [map_smul]
    by_cases hp : p∈W
    · exact congrArg (fun y : F => b p • y) (hD p hp)
    · have hbp : b p=0 := by
        by_contra hn
        exact hp (hKW (hSupp (subset_closure hn)))
      simp [hbp]
  have hVSupp : closure {p | V.atPoint p≠0}⊆K := by
    apply closure_minimal _ hKclosed
    intro p hp
    apply hSupp
    apply subset_closure
    change b p≠0
    intro h
    exact hp (show V.atPoint p=0 by change b p • N p=0; rw [h,zero_smul])
  exact ⟨V,hDer,hVSupp,hK.of_isClosed_subset isClosed_closure hVSupp⟩

#print axioms actual_proper_common_band_compact_transverse_fields
end CannasHarness.Smooth.Ch30BookCircle
