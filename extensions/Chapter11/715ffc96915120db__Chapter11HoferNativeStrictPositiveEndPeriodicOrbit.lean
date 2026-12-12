import CannasHarness.Chapter11HoferNativeObservedBoundsFromStrictJ
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! For a given escaping positive finite-energy end, compact
strict-J coercivity, a pinned official compact Whitney embedding,
and the existing true complete Reeb flow yield a nonconstant
periodic Reeb trajectory of exact action period. The end itself
is not constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function Manifold Bundle MeasureTheory Topology
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip Ch27NativeCompactFlow Ch30ActualCircleCoupling
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- The exact official compact smooth embedding input. No claim
of the sharp Whitney dimension bound is used. -/
theorem native_compact_Whitney_observation :
    ∃ (n : ℕ) (j : M→EuclideanSpace ℝ (Fin n)),
      ContMDiff IE 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ j ∧
      IsClosedEmbedding j ∧
      ∀ x : M,Injective (mfderiv IE 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) j x) :=
  exists_embedding_euclidean_of_compact (I:=IE) (M:=M)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem native_horizontal_strict_J_nonnegative
    (α : Form E M 1) (J : M→E→L[ℝ]E)
    (hJ : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v)) :
    ∀ (p : M) (v : E),Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v) := by
  intro p v hv
  by_cases h : v=0
  · subst v
    rw [map_zero]
    let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
    change 0≤B (![0,0] : Fin 2→E)
    rw [B.map_coord_zero (0:Fin 2) rfl]
  · exact (hJ p v hv h).le

/-- The actual action-period orbit of a given genuine periodic
positive escaping end on a compact closed real manifold. No
observation, derivative bound, flow, slice limit, or convergence
is supplied in the hypothesis. -/
theorem actual_finite_hofer_strict_J_periodic_escaping_end_exact_action_orbit
    (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeHalfStripCRMap α R (fun p v=>J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  obtain ⟨n,j,hj,hjEmb,_⟩ := native_compact_Whitney_observation (E:=E) (M:=M)
  letI : FirstCountableTopology M := hjEmb.isEmbedding.firstCountableTopology
  have hK : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow R hK
  have hBd := native_observed_reeb_end_bounds_of_compact_strict_J α hα R hR J hJC hJPos F Φ hΦ j hj
  exact actual_finite_hofer_native_observed_positive_end_return α hα R hR (fun p v=>J p v) F
    (native_horizontal_strict_J_nonnegative α J hJPos) hSeam hPer hE hEscape Φ hΦ j hj
    hjEmb.isEmbedding.injective hBd

#print axioms native_compact_Whitney_observation
#print axioms actual_finite_hofer_strict_J_periodic_escaping_end_exact_action_orbit
end CannasHarness.Smooth.Ch11HoferEnergy
