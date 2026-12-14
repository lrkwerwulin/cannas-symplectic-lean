import CannasHarness.Chapter24ActualFreeOrbitGenerator
import CannasHarness.Chapter24ActualNormalResidualHamiltonian
import CannasHarness.Chapter24ActualNormalResidualFree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Cannas §24.3 b010: under the actual first smooth reduction, the
literal residual moment admits zero as a regular value if the original
group acts freely on the actual original zero fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualResidualRegular

open Ch24ActualFreeOrbit

section NativeHamiltonDifferential

variable {D G E M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Use the true continuous dual in the derivative and finite
dimensional biduality only to extract an annihilating vector. -/
private theorem exists_native_annihilator (L : E →L[ℝ] (D →L[ℝ] ℝ))
    (hn : ¬Surjective L) : ∃ X : D, X ≠ 0 ∧ ∀ v : E, L v X = 0 := by
  let C : (D →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ D :=
    ⟨⟨ContinuousLinearMap.toLinearMap,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let P := C.comp L.toLinearMap
  have hnP : ¬Surjective P := by
    intro hp
    apply hn
    intro ℓ
    obtain ⟨v,hv⟩ := hp (C ℓ)
    exact ⟨v,ContinuousLinearMap.ext (fun X ↦ congrArg (fun η : Module.Dual ℝ D ↦ η X) hv)⟩
  have hProper : LinearMap.range P < ⊤ := lt_top_iff_ne_top.mpr (fun h ↦ hnP (LinearMap.range_eq_top.mp h))
  obtain ⟨a,ha,hK⟩ := (LinearMap.range P).exists_le_ker_of_lt_top hProper
  let d := Module.evalEquiv ℝ D
  obtain ⟨X,hX⟩ := d.surjective a
  have hx : X ≠ 0 := by
    intro hx
    apply ha
    have hdz : d X = 0 := by rw [hx,map_zero]
    exact hX.symm.trans hdz
  exact ⟨X,hx,fun v ↦ (congrArg (fun b : Module.Dual ℝ (Module.Dual ℝ D) ↦ b (P v)) hX).trans
    (show a (P v) = 0 from hK ⟨v,rfl⟩)⟩

/-- The genuine moment differential is onto at a free point: the
native Hamilton equation plus nondegeneracy kills every putative
nonzero annihilator of its image. -/
theorem actualMomentDerivative_surjective_of_free
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (p : M)
    (hf : ∀ g : G, ψ.action g p = p → g = 1) :
    Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) := by
  let A : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p
  change Surjective A
  by_contra hn
  obtain ⟨X,hX,hA⟩ := exists_native_annihilator A hn
  let c := ContinuousLinearMap.apply ℝ ℝ X
  have hc : ContMDiff 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) ∞ c := c.contMDiff
  have hd := mfderiv_comp (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,D →L[ℝ] ℝ)) (I'' := 𝓘(ℝ,ℝ)) p
    (hc.mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
  rw [c.mfderiv_eq] at hd
  have hpair (v : E) : w.form.eval₂ p (ψ.fundamental X p) v = 0 := by
    have hh := DFunLike.congr_fun hd v
    exact (hm.hamiltonian X p v).symm.trans (hh.trans (hA v))
  have hz := w.isSymplectic.2.2 p (ψ.fundamental X p) hpair
  have hZ : ψ.fundamental (0 : D) p = 0 := by
    change mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 0 = 0
    exact map_zero _
  exact hX (actualFreeOrbitGenerator_injective ψ p hf (hz.trans hZ.symm))

end NativeHamiltonDifferential

open Ch22OrbitStabilizer Ch24NativeNormalResidualDual
open Ch24ActualResidualZeroStages Ch24ActualNormalResidualHamiltonian
open Ch24ActualNormalResidualFree

variable {C D E F G M A B : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]
  (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)

local notation "fres" => descendedResidualFunctional N e ψ w μ hm
local notation "β" => actualOnFirstQuotientAction N e ψ w μ hm r

include r in
/-- Regularity is on the actual residual zero fiber of the literal
descended momentum, and is conditional on the real first reduction
data. It says nothing about regularity of the entire first zero fiber. -/
theorem actualResidualZero_regular_of_directZero_free
    (hf : ∀ (x : M), μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)
    (y : firstQuotientType N e ψ w μ hm) (hy : fres y = 0) :
    Surjective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,F →L[ℝ] ℝ) fres y) := by
  apply actualMomentDerivative_surjective_of_free β r.reducedForm fres
    (actualResidualFunctional_isMomentMap N e ψ w μ hm r) y
  letI : MulAction G M := asMulAction ψ
  let z : residualZeroSubAction N e ψ w μ hm := ⟨y,hy⟩
  intro g hg
  apply (residualZero_free_of_directZero_free N e ψ w μ hm hf) z g
  exact Subtype.ext hg

#print axioms actualMomentDerivative_surjective_of_free
#print axioms actualResidualZero_regular_of_directZero_free
end CannasHarness.Smooth.Ch24ActualResidualRegular
