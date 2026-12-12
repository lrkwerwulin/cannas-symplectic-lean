import CannasHarness.Chapter27ActualPivotLineUniqueBands
import CannasHarness.Chapter27ActualIntegerCircleCriticalValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine Ch27IntegerSubtorus Ch27ActualLatticeCensor
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The actual lattice pairing is strictly positive on its own real
lattice direction when at least the given pivot component is nonzero. -/
theorem actual_lattice_pairing_on_own_direction_pos (k : I → ℤ) (j : I) (hj : k j≠0) :
    0 < integerCovectorPairing k (integerRealDirection k) := by
  rw [integerCovectorPairing_apply]
  change 0 < ∑ i : I, (k i : ℝ) * (k i : ℝ)
  have hj' : (k j : ℝ)≠0 := by exact_mod_cast hj
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (k i : ℝ))
    ⟨j,Finset.mem_univ j,mul_self_pos.mpr hj'⟩

/-- A full actual projected value and one constant lattice height
determine the exact original native coordinate covector uniquely. -/
theorem actual_pivot_projection_and_lattice_pairing_injective
    (k : I → ℤ) (j : I) (hj : k j≠0) {x y : I → ℝ}
    (hP : integerPivotProjection k j y=integerPivotProjection k j x)
    (hH : integerCovectorPairing k y=integerCovectorPairing k x) : y=x := by
  obtain ⟨t,ht⟩ := (integerPivotProjection_eq_iff k j hj x y).mp hP
  have hh := congrArg (integerCovectorPairing k) ht
  rw [map_add,map_smul,smul_eq_mul,hH] at hh
  have hz : t*integerCovectorPairing k (integerRealDirection k)=0 := by linarith
  have ht0 : t=0 := (mul_eq_zero.mp hz).resolve_right
    (ne_of_gt (actual_lattice_pairing_on_own_direction_pos k j hj))
  rw [ht,ht0,zero_smul,add_zero]

section Original
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A genuinely globally fixing integer one-parameter subtorus imposes
an actual affine equation on the original moment range. Native critical
values are finite and the exact real height is continuous on the
connected source, forcing it to be constant across all of M. -/
theorem actual_globally_trivial_lattice_height_constant :
    letI := standardCircleProductChartedSpace I
    ∀ (k : I → ℤ) (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p=p) →
      ∀ p q : M, originalIntegerCircleHeight μ k p=originalIntegerCircleHeight μ k q := by
  letI := standardCircleProductChartedSpace I
  intro k ψ w μ hμ hFix p q
  let F := originalLatticeCriticalValues (E := E) μ k
  have hF : F.Finite := actual_integer_circle_critical_values_finite k ψ w μ hμ
  have hf : Continuous (originalIntegerCircleHeight μ k) :=
    (integerCovectorPairing k).continuous.comp
      (nativeCircleDualCoordinates.continuous.comp hμ.smooth.continuous)
  have hMaps : MapsTo (originalIntegerCircleHeight μ k) univ F := by
    intro a _
    exact ⟨a,(original_lattice_critical_iff_actual_integer_circle_fixed k ψ w μ hμ a).mpr
      (hFix a),rfl⟩
  exact isPreconnected_univ.constant_of_mapsTo hF.isDiscrete hf.continuousOn hMaps
    (mem_univ p) (mem_univ q)

/-- Exact non-effective rank-reduction branch: the true affine equation
of a globally fixing nonzero lattice circle identifies the original
fibres with the SAME lower moment fibres and lifts lower convexity.
No quotient action, saturation, or effectivity is assumed. -/
theorem actual_original_trivial_circle_reduces_A_and_B :
    letI := standardCircleProductChartedSpace I
    ∀ (k : I → ℤ) (j : I), k j≠0 →
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p=p) →
      let P := fun q : M => integerTransposeCovector (integerPivotColumn k j) (μ q)
      (∀ ξ, IsPreconnected (P ⁻¹' ({ξ} : Set _))) →
      Convex ℝ (range P) →
      (∀ η, IsPreconnected (μ ⁻¹' ({η} : Set _))) ∧ Convex ℝ (range μ) := by
  letI := standardCircleProductChartedSpace I
  intro k j hj ψ w μ hμ hFix P hA hB
  let L := nativeCircleDualCoordinates (I := I)
  let A := integerPivotColumn k j
  let K := integerCovectorPairing k
  have hHeight (p q : M) : K (L (μ p))=K (L (μ q)) :=
    actual_globally_trivial_lattice_height_constant k ψ w μ hμ hFix p q
  have hProj (l₁ l₂ : CircleProductModel I →L[ℝ] ℝ)
      (h : integerTransposeCovector A l₁=integerTransposeCovector A l₂) :
      integerPivotProjection k j (L l₁)=integerPivotProjection k j (L l₂) := by
    rw [← native_pivot_transpose_coordinate_exact k j l₁,← native_pivot_transpose_coordinate_exact k j l₂,h]
  have hEq (p q : M) : P p=P q → μ p=μ q := fun hpq => L.injective
    (actual_pivot_projection_and_lattice_pairing_injective k j hj (hProj (μ p) (μ q) hpq) (hHeight p q))
  constructor
  · intro η
    by_cases hN : (μ ⁻¹' ({η} : Set _)).Nonempty
    · obtain ⟨p,hp⟩ := hN
      have hpμ : μ p=η := mem_singleton_iff.mp hp
      have hF : μ ⁻¹' ({η} : Set _) = P ⁻¹' ({P p} : Set _) := by
        ext q
        constructor
        · intro hq
          apply mem_singleton_iff.mpr
          exact congrArg (integerTransposeCovector A) ((mem_singleton_iff.mp hq).trans hpμ.symm)
        · intro hq
          exact mem_singleton_iff.mpr ((hEq q p (mem_singleton_iff.mp hq)).trans hpμ)
      rw [hF]
      exact hA (P p)
    · rw [not_nonempty_iff_eq_empty.mp hN]
      exact isPreconnected_empty
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
    obtain ⟨r,hr⟩ := hB (mem_range_self p) (mem_range_self q) ha hb hab
    refine ⟨r,L.injective ?_⟩
    let z := a • μ p+b • μ q
    have hPr : integerTransposeCovector A (μ r)=integerTransposeCovector A z := by
      apply ContinuousLinearMap.ext
      intro v
      exact congrArg (fun l : CircleProductModel (OffPivot j) →L[ℝ] ℝ => l v) hr
    have hK : K (L (μ r))=K (L z) := by
      change K (L (μ r))=K (L (a • μ p+b • μ q))
      rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hHeight p r,hHeight q r,
        ← add_smul,hab,one_smul]
    exact actual_pivot_projection_and_lattice_pairing_injective k j hj
      (hProj (μ r) z hPr) hK
end Original

#print axioms actual_lattice_pairing_on_own_direction_pos
#print axioms actual_pivot_projection_and_lattice_pairing_injective
#print axioms actual_globally_trivial_lattice_height_constant
#print axioms actual_original_trivial_circle_reduces_A_and_B
end CannasHarness.Smooth.Ch27HigherRank
