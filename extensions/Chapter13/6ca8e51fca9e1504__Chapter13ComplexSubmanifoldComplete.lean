import CannasHarness.Chapter13NativePullbackTwoForm
import CannasHarness.CodexAIGCAlmostComplex

/-!
# Cannas Proposition13.4: actual almost-complex submanifolds are symplectic

Print76/PDF84:b004–005. The unchanged historical statement is proved on
the original native submanifold/inclusion. Smoothness and closedness are
actual chartwise pullback properties; nondegeneracy uses the genuine
inclusion derivative, J-invariance of its actual range, and compatibility.
The stronger immersion theorem does not require a closed/proper embedding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13ComplexSubmanifoldComplete
open Ch13NativePullbackTwoForm
variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Native nondegeneracy on an actual immersion whose derivative range
is J-invariant. No compatible structure on the source is supplied. -/
theorem invariant_immersion_nondegenerate (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) (hJ : J.IsCompatible w) (i : N → M)
    (hInj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p))
    (hInv : ∀ p, ∀ u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap,
      J.endomorphism (i p) u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap) :
    (Form.pullback (E := F) i w.form).IsNondegenerate := by
  obtain ⟨g,hg⟩ := hJ
  intro p u hRad
  let di : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p
  have hJu : J.endomorphism (i p) (di u) ∈ LinearMap.range di.toLinearMap :=
    hInv p (di u) ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := hJu
  have hZero : Form.eval₂ w.form (i p) (di u) (J.endomorphism (i p) (di u)) = 0 := by
    have h := hRad v
    change w.form (i p) (di ∘ (![u,v] : Fin 2 → F)) = 0 at h
    have ht : di ∘ (![u,v] : Fin 2 → F) = ![di u,di v] := by
      funext j
      fin_cases j <;> rfl
    have hPair : Form.eval₂ w.form (i p) (di u) (di v) = 0 :=
      (congrArg (fun args : Fin 2 → E => (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (i p)) args) ht).symm.trans h
    exact (congrArg (fun z : E => Form.eval₂ w.form (i p) (di u) z) hv).symm.trans hPair
  by_contra hu
  have hdu : di u ≠ 0 := fun hz => hu ((hInj p) (hz.trans di.map_zero.symm))
  have hPos := (g.metric (i p)).positive (di u) hdu
  rw [hg,hZero] at hPos
  exact lt_irrefl (0 : ℝ) hPos

/-- Stronger faithful version of the book theorem: any genuine smooth
immersion with J-invariant tangent image pulls ω back to a native symplectic
form. There is no extra closed-image, properness, or compactness assumption. -/
theorem invariant_immersion_symplectic (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) (hJ : J.IsCompatible w) (i : N → M)
    (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hInj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p))
    (hInv : ∀ p, ∀ u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap,
      J.endomorphism (i p) u ∈ LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p).toLinearMap) :
    (Form.pullback (E := F) i w.form).IsSymplectic := by
  have hSC := form₂_smooth_closed_of_local_pullbacks w.isSymplectic.1
    (Form.pullback (E := F) i w.form) (fun p =>
      ⟨univ,i,isOpen_univ,mem_univ p,hi.contMDiffOn,fun _ _ => rfl⟩)
  exact ⟨hSC.1,hSC.2 w.isSymplectic.2.1,invariant_immersion_nondegenerate J w hJ i hInj hInv⟩

/-- Exact unchanged archived Proposition13.4 type, on the original
actual ClosedSubmanifold with its real inclusion and derivative. -/
theorem almostComplexSubmanifold_isSymplectic (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) (S : ClosedSubmanifold F N E M) :
    almostComplexSubmanifoldIsSymplecticStatement J w S := by
  intro hJ hS
  exact invariant_immersion_symplectic J w hJ S.inclusion S.closedEmbedding.1.1
    S.closedEmbedding.1.2 hS

/-- The actual resulting symplectic form on the actual source manifold. -/
def inducedSymplecticForm (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) (S : ClosedSubmanifold F N E M)
    (hJ : J.IsCompatible w) (hS : IsAlmostComplexSubmanifold J S) : SymplecticForm F N :=
  ⟨Form.pullback (E := F) S.inclusion w.form,almostComplexSubmanifold_isSymplectic J w S hJ hS⟩

#print axioms invariant_immersion_nondegenerate
#print axioms invariant_immersion_symplectic
#print axioms almostComplexSubmanifold_isSymplectic
#print axioms inducedSymplecticForm
end CannasHarness.Smooth.Ch13ComplexSubmanifoldComplete
