import CannasHarness.Chapter27ActualIntegerCircleCriticalValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualLatticeCensor
open Ch27ActualIntegerLine Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual original native values excluding all countably many true
integer scalar degeneracies. It is intentionally NOT named regular values. -/
def latticeSafeMomentValues (μ : M → CircleProductModel I →L[ℝ] ℝ) :
    Set (CircleProductModel I →L[ℝ] ℝ) :=
  {ξ | ∀ k : I → ℤ, k≠0 →
    integerCovectorPairing k (nativeCircleDualCoordinates ξ) ∉
      originalLatticeCriticalValues (E := E) μ k}

/-- Actual original compact torus moment map: this particular subset of
the original NATIVE dual is dense. The excluded critical value sets are
genuine finite ones, all from the original scalar moment components. -/
theorem actual_native_lattice_safe_values_dense [CompactSpace M] [T2Space M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → Dense (latticeSafeMomentValues (E := E) μ) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  let V := originalLatticeCriticalValues (E := E) μ
  have hV (k : I → ℤ) (_hk : k≠0) : (V k).Finite :=
    actual_integer_circle_critical_values_finite k ψ w μ hμ
  have hD := all_actual_lattice_censors_have_dense_complement V hV
  exact hD.preimage (nativeCircleDualCoordinates (I := I)).isOpenMap

omit [CompleteSpace E] in
/-- At every point of the ORIGINAL fiber over a lattice-safe value,
each actual nonzero integer-direction derivative is nonzero, and each
actual integer circle moves the point somewhere. This does not assume
or infer yet that every real infinitesimal stabilizer is detected. -/
theorem actual_lattice_safe_fiber_excludes_integer_circles :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ ξ∈latticeSafeMomentValues (E := E) μ,
        ∀ p : M, μ p=ξ → ∀ k : I → ℤ, k≠0 →
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p≠0 ∧
          ∃ z : Fin 1 → Circle, ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ ξ hξ p hp k hk
  have hn : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p≠0 := by
    intro h₀
    apply hξ k hk
    refine ⟨p,h₀,?_⟩
    rw [originalIntegerCircleHeight,hp]
  refine ⟨hn,?_⟩
  by_contra! hAll
  exact hn ((original_lattice_critical_iff_actual_integer_circle_fixed k ψ w μ hμ p).mpr hAll)

/-- Every true open nonempty patch in the original native codomain
contains a value safe from all integer-circle critical hyperplanes. -/
theorem actual_native_open_patch_contains_lattice_safe_value [CompactSpace M] [T2Space M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ U : Set (CircleProductModel I →L[ℝ] ℝ),
        IsOpen U → U.Nonempty → ∃ ξ∈U, ξ∈latticeSafeMomentValues (E := E) μ := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ U hU hUN
  obtain ⟨ξ,hξU,hξ⟩ := (actual_native_lattice_safe_values_dense ψ w μ hμ).inter_open_nonempty U hU hUN
  exact ⟨ξ,hξU,hξ⟩

#print axioms actual_native_lattice_safe_values_dense
#print axioms actual_lattice_safe_fiber_excludes_integer_circles
#print axioms actual_native_open_patch_contains_lattice_safe_value
end CannasHarness.Smooth.Ch27ActualLatticeCensor
