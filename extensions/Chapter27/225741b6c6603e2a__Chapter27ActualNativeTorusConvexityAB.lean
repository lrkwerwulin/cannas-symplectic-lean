import CannasHarness.Chapter27ActualMomentFullRankConvexStep
import CannasHarness.Chapter27ActualGloballyTrivialCircleReduction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine Ch27IntegerSubtorus Ch27GeneralConvexity Ch27ActualLatticeCensor
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Native A_m and B_m for original standard torus actions at this
finite index type, without an effectiveness or a supplied rank premise. -/
def OriginalNativeTorusAB (I : Type u) [Fintype I] : Prop :=
  letI := standardCircleProductChartedSpace I
  ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
    (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
    IsMomentMap ψ w μ →
    (∀ η, IsPreconnected (μ ⁻¹' ({η} : Set _))) ∧ Convex ℝ (range μ)

/-- First two original clauses of Cannas Theorem 27.1, for every
finite-dimensional native compact torus. True rank induction has
both a dense-full-rank branch and a genuinely ineffective branch:
a nonzero integer circle globally fixing M imposes an actual affine
constraint and reduces to a smaller native torus. Empty levels are
preconnected; attained levels are connected. No auxiliary induction
hypothesis, supplied good values, or external convexity theorem. -/
theorem actual_original_native_torus_A_and_B :
    ∀ (I : Type u) [Fintype I], OriginalNativeTorusAB (E := E) (M := M) I := by
  classical
  let T : ℕ → Prop := fun n => ∀ (I : Type u) [Fintype I],
    Fintype.card I=n → OriginalNativeTorusAB (E := E) (M := M) I
  have hT (n : ℕ) : T n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro I instI hn
      letI : Fintype I := instI
      letI := standardCircleProductChartedSpace I
      intro ψ w μ hμ
      by_cases hn0 : n=0
      · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp (hn.trans hn0)
        let L := nativeCircleDualCoordinates (I := I)
        have hEq (x y : CircleProductModel I →L[ℝ] ℝ) : x=y :=
          L.injective (funext fun i => isEmptyElim i)
        constructor
        · intro η
          have hF : μ ⁻¹' ({η} : Set _) = univ := by
            ext p
            exact ⟨fun _ => mem_univ p,fun _ => mem_singleton_iff.mpr (hEq (μ p) η)⟩
          rw [hF]
          exact isPreconnected_univ
        · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b _ha _hb _hab
          exact ⟨p,hEq (μ p) (a • μ p+b • μ q)⟩
      · letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
        have hLower (k : I → ℤ) (j : I) :
            let P := fun q : M => integerTransposeCovector (integerPivotColumn k j) (μ q)
            (∀ ξ, IsPreconnected (P ⁻¹' ({ξ} : Set _))) ∧ Convex ℝ (range P) := by
          let J := OffPivot j
          letI := standardCircleProductChartedSpace J
          let A := integerPivotColumn k j
          let ψ' := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
          let P := fun q : M => integerTransposeCovector A (μ q)
          have hμ' : IsMomentMap ψ' w P := actual_pivot_restriction_isMomentMap k j ψ w μ hμ
          have hlt : Fintype.card (OffPivot j) < Fintype.card I :=
            Fintype.card_subtype_lt (p := fun i : I => i≠j) (not_not.mpr rfl)
          have hlt' : Fintype.card J<n := by simpa only [hn] using hlt
          exact (ih _ hlt' J rfl) ψ' w P hμ'
        by_cases hK : ∀ k : I → ℤ, k≠0 →
            ∃ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p
        · have hR := actual_original_full_rank_source_dense_of_no_global_lattice_circle ψ w μ hμ hK
          exact ⟨actual_original_dense_rank_A_induction_step ψ w μ hμ hR (fun k j _ ξ => (hLower k j).1 ξ),
            actual_original_dense_rank_B_induction_step ψ w μ hμ hR (fun k j _ ξ => (hLower k j).1 ξ)⟩
        · push Not at hK
          obtain ⟨k,hk,hFix⟩ := hK
          have hj' : ∃ j : I, k j≠0 := by
            by_contra hN
            push Not at hN
            exact hk (funext hN)
          obtain ⟨j,hj⟩ := hj'
          exact actual_original_trivial_circle_reduces_A_and_B k j hj ψ w μ hμ hFix
            (hLower k j).1 (hLower k j).2
  intro I instI
  exact hT (Fintype.card I) I rfl

/-- The literal first item on actually attained levels. -/
theorem actual_original_native_torus_moment_fibres_connected
    (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ η ∈ range μ, IsConnected (μ ⁻¹' ({η} : Set _)) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ η hη
  obtain ⟨p,hp⟩ := hη
  exact ⟨⟨p,mem_singleton_iff.mpr hp⟩,(actual_original_native_torus_A_and_B I ψ w μ hμ).1 η⟩

#print axioms actual_original_native_torus_A_and_B
#print axioms actual_original_native_torus_moment_fibres_connected
end CannasHarness.Smooth.Ch27HigherRank
