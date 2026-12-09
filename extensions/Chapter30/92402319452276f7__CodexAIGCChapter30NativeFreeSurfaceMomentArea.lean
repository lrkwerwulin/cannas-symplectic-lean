import CannasHarness.CodexAIGCChapter30NativeFreeSurfaceWeights
import CannasHarness.CodexAIGCChapter30NativeCartanMomentFunctions

/-! The actual Hamiltonian surface area in Homework 23(5).
Combine the true moment equation, literal original integral and
genuine signed weights, without a connectedness or two-points axiom. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Module MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

section Moment

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M}

/-- The actual invariant zero-form of a Hamiltonian function has
invariance deduced from its genuine moment equation, as in 23(3). -/
def nativeSurfaceHamiltonianScalar (Ω : nativeInvariantSmoothForms a 2) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a Ω.val μ) : nativeInvariantSmoothForms a 0 :=
  ⟨nativeFunctionForm (E := E) μ,nativeFunctionForm_isSmooth μ hμ,
    (nativeFunctionForm_invariant_iff a μ).2
      (nativeCircleHamiltonian_invariant a Ω.val μ hμ h)⟩

/-- The actual two even coefficients of the Hamiltonian circle form,
with the momentum variable of Cartan degree two. -/
def nativeSurfaceHamiltonianCartan (Ω : nativeInvariantSmoothForms a 2) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a Ω.val μ) : NativeEvenInvariantForms a
  | 0 => nativeSurfaceHamiltonianScalar Ω μ hμ h
  | 1 => Ω
  | _ + 2 => 0

theorem nativeSurfaceHamiltonianCartan_closed
    (Ω : nativeInvariantSmoothForms a 2) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a Ω.val μ) :
    NativeEvenCartanEquations a 1 (nativeSurfaceHamiltonianCartan Ω μ hμ h) := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  apply Subtype.ext
  exact h

end Moment

section Area

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  {a : NativeCircleAction E M} (b₀ : Basis (Fin 1 × Fin 2) ℝ E)

/-- Homework 23(5), radian normalization. The literal original top
integral is (2pi) times the sum of fixed point moment values with
the actual oriented signed unit weights. The theorem does not
assume two fixed points, or even connectedness. -/
theorem nativeFreeHamiltonianSurface_area
    (hfixed : a.fixedLocus.Finite)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex 0)) M)
    (hfree : ∀ (g : Circle) (x : M), x ∈ a.movingLocus → a.act g x = x → g = 1)
    (Ω : nativeInvariantSmoothForms a 2) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a Ω.val μ) :
    letI : Fintype a.fixedLocus := hfixed.fintype
    ∃ C : ∀ x : a.fixedLocus, NativePositiveWeightedIFTChart (n := 1) a x.val b₀,
      (∀ x, (C x).weights 0 = 1 ∨ (C x).weights 0 = -1) ∧
      compactTopIntegral (weightedReferenceMeasure (n := 1) b₀) (b₀.reindex (weightedShellIndex 0)) Ω.val =
        2*Real.pi * ∑ x : a.fixedLocus, ((C x).weights 0 : ℝ) * μ x.val := by
  letI : Fintype a.fixedLocus := hfixed.fintype
  let A := nativeSurfaceHamiltonianCartan Ω μ hμ h
  have hA := nativeSurfaceHamiltonianCartan_closed Ω μ hμ h
  obtain ⟨C,H⟩ := genuineWeightedExcision_compactReal a (m := 0) b₀ hfixed ho A hA
  have hs (x : a.fixedLocus) := nativeSurfaceChart_weights_signedOne (C x) hfree
  refine ⟨C,hs,?_⟩
  have hL : compactTopIntegral (weightedReferenceMeasure (n := 1) b₀) (b₀.reindex (weightedShellIndex 0))
      Ω.val = ∑ x : a.fixedLocus, μ x.val * ((2*Real.pi) / ((C x).weights 0 : ℝ)) := by
    change compactTopIntegral (weightedReferenceMeasure (n := 1) b₀) (b₀.reindex (weightedShellIndex 0)) Ω.val =
      ∑ x : a.fixedLocus, nativeZeroScalar (A 0).val x.val * ((2*Real.pi) / ((C x).weights 0 : ℝ))
    have H' := H
    change compactTopIntegral (weightedReferenceMeasure (n := 1) b₀) (b₀.reindex (weightedShellIndex 0)) Ω.val =
      ∑ x : a.fixedLocus, nativeZeroScalar (A 0).val x.val *
        ((2*Real.pi)^1 / ∏ j : Fin 1, ((C x).weights j : ℝ)) at H'
    simpa only [pow_one,Fin.prod_univ_one] using H' 
  rw [hL,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hs x with hw|hw <;> rw [hw] <;> push_cast <;> ring

/-- The same area formula on the literal bundled symplectic form
of a Hamiltonian surface, with the textbook sign convention. -/
theorem nativeFreeSymplecticHamiltonianSurface_area
    (hfixed : a.fixedLocus.Finite)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex 0)) M)
    (hfree : ∀ (g : Circle) (x : M), x ∈ a.movingLocus → a.act g x = x → g = 1)
    (Ω : SymplecticForm E M) (hω : a.Invariant Ω.form) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a Ω.form μ) :
    letI : Fintype a.fixedLocus := hfixed.fintype
    ∃ C : ∀ x : a.fixedLocus, NativePositiveWeightedIFTChart (n := 1) a x.val b₀,
      (∀ x, (C x).weights 0 = 1 ∨ (C x).weights 0 = -1) ∧
      compactTopIntegral (weightedReferenceMeasure (n := 1) b₀) (b₀.reindex (weightedShellIndex 0)) Ω.form =
        2*Real.pi * ∑ x : a.fixedLocus, ((C x).weights 0 : ℝ) * μ x.val :=
  nativeFreeHamiltonianSurface_area b₀ hfixed ho hfree ⟨Ω.form,Ω.isSymplectic.1,hω⟩ μ hμ h

end Area

end CannasHarness.Smooth.NativeCartanExcision
