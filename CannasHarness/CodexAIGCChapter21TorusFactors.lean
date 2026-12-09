import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCDelzant

/-! # §21.4: Hamiltonian actions of an actual product of circles -/
set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch21Torus

variable {n : ℕ}

/-- The actual inclusion of the (i)-th circle, with all other coordinates 1. -/
def includeFactor (i : Fin n) : Circle →* Torus n where
  toFun z j := if j = i then z else 1
  map_one' := by funext j; simp
  map_mul' z w := by
    funext j
    by_cases h : j = i <;> simp [h]

/-- The actual complementary product subgroup, not just the other individual factors. -/
def restOfTorus (i : Fin n) : Subgroup (Torus n) where
  carrier := {t | t i = 1}
  one_mem' := rfl
  mul_mem' := by
    intro t u ht hu
    change t i = 1 at ht
    change u i = 1 at hu
    change t i * u i = 1
    rw [ht, hu, mul_one]
  inv_mem' := by
    intro t ht
    change t i = 1 at ht
    change (t i)⁻¹ = 1
    rw [ht, inv_one]

/-- The distinguished period-one loop generating the chosen circle factor. -/
def periodOneFactor (i : Fin n) (t : ℝ) : Torus n :=
  includeFactor i (Circle.exp (2 * Real.pi * t))

variable {D E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [ChartedSpace D (Torus n)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The infinitesimal generator of the restriction to the actual factor,
evaluated by differentiating its orbit curve. -/
def factorGenerator (ψ : SmoothAction D (Torus n) E M) (i : Fin n) (p : M) :
    TangentSpace 𝓘(ℝ,E) p :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ ↦ ψ.action (periodOneFactor i t) p) 0 (1 : ℝ)

/-- The original factorwise definition: each restriction admits a Hamiltonian
and that function is invariant under the actual complementary subgroup. -/
def IsHamiltonianOnTorusFactors (ψ : SmoothAction D (Torus n) E M)
    (w : SymplecticForm E M) : Prop :=
  ψ.IsSymplectic w ∧
  ∀ i : Fin n, ∃ H : M → ℝ,
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H ∧
    (∀ (p : M) (v : TangentSpace 𝓘(ℝ,E) p),
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p v =
        Form.eval₂ w.form p (factorGenerator ψ i p) v) ∧
    ∀ g ∈ restOfTorus i, ∀ p, H (ψ.action g p) = H p

#print axioms includeFactor
#print axioms restOfTorus
#print axioms factorGenerator
#print axioms IsHamiltonianOnTorusFactors
end CannasHarness.Smooth.Ch21Torus
