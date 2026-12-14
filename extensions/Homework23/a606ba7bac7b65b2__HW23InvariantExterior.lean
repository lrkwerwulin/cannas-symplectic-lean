import CannasHarness.HW23ExteriorSigns
import CannasHarness.HW23CartanPolynomial
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Actual exterior-cotangent sections on a real manifold. A smooth form is
locally generated over the smooth functions by smooth one-forms. The
degree calculation works for every subalgebra of sections, in particular
the one cut out by literal circle pullback. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open scoped Manifold ContDiff TensorProduct
open ExteriorAlgebra Topology Polynomial

namespace CannasHarness.HW23

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Sections of the exterior algebra of the actual cotangent space. -/
abbrev Sections := (x : M) → ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I x))
variable [IsManifold I 1 M]

/-- Smoothness is local. Adjoin also the sections with zero germ, so that
local expressions may be extended arbitrarily away from a neighbourhood.
Smoothness of a one-form is smoothness, on the tangent bundle, of its
fibrewise-linear evaluation function. -/
def germAlgebra (p : M) : Subalgebra ℝ (Sections I M) :=
  Algebra.adjoin ℝ {s |
    (∃ U ∈ 𝓝 p, ∀ q ∈ U, s q = 0) ∨
    (∃ (f : M → ℝ) (U : Set M), U ∈ 𝓝 p ∧
      ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U ∧ s = fun q => algebraMap ℝ _ (f q)) ∨
    (∃ (w : (q : M) → Module.Dual ℝ (TangentSpace I q)) (U : Set M),
      U ∈ 𝓝 p ∧ ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
        (fun v : TangentBundle I M => w v.1 v.2) {v | v.1 ∈ U} ∧
      s = fun q => ι ℝ (w q))}

variable [MulAction Circle M]

/-- Pullback on each actual cotangent exterior fibre of the rotation. -/
def rotationPull (z : Circle) (p : M) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I (z • p))) →ₐ[ℝ]
      ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I p)) :=
  ExteriorAlgebra.map (LinearMap.dualMap (mfderiv I I (fun q : M => z • q) p).toLinearMap)

/-- No freeness, effectiveness, or equivariance of a chosen frame is used. -/
def invariantForms : Subalgebra ℝ (Sections I M) where
  carrier := {s | (∀ p, s ∈ germAlgebra I M p) ∧
    (∀ (z : Circle) (p : M), rotationPull I M z p (s (z • p)) = s p)}
  algebraMap_mem' r := by
    refine ⟨fun p => (germAlgebra I M p).algebraMap_mem r, ?_⟩
    intro z p
    exact (rotationPull I M z p).commutes r
  zero_mem' := ⟨fun p => (germAlgebra I M p).zero_mem, fun z p => map_zero (rotationPull I M z p)⟩
  one_mem' := ⟨fun p => (germAlgebra I M p).one_mem, fun z p => map_one (rotationPull I M z p)⟩
  add_mem' := by
    rintro s t ⟨hs, es⟩ ⟨ht, et⟩
    refine ⟨fun p => (germAlgebra I M p).add_mem (hs p) (ht p), ?_⟩
    intro z p
    rw [Pi.add_apply, Pi.add_apply, map_add, es, et]
  mul_mem' := by
    rintro s t ⟨hs, es⟩ ⟨ht, et⟩
    refine ⟨fun p => (germAlgebra I M p).mul_mem (hs p) (ht p), ?_⟩
    intro z p
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, es, et]

/-- Ordinary homogeneity, tested in the exterior power of every fibre. -/
def formDegree (S : Subalgebra ℝ (Sections I M)) (i : ℕ) : Submodule ℝ S where
  carrier := {s | ∀ p : M, s.val p ∈ ⋀[ℝ]^i (Module.Dual ℝ (TangentSpace I p))}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy p => Submodule.add_mem _ (hx p) (hy p)
  smul_mem' := fun r _ hx p => Submodule.smul_mem _ r (hx p)

omit [IsManifold I 1 M] [MulAction Circle M] in
theorem sections_swap (S : Subalgebra ℝ (Sections I M))
    {i k : ℕ} {a b : S} (ha : a ∈ formDegree I M S i) (hb : b ∈ formDegree I M S k) :
    a * b = (-1:ℝ)^(i*k) • (b*a) := by
  apply Subtype.ext
  funext p
  exact fibre_swap (ha p) (hb p)

abbrev equivariant := (invariantForms I M) ⊗[ℝ] Polynomial ℂ

def totalDegree (n : ℕ) : Submodule ℝ (equivariant I M) :=
  pure (formDegree I M (invariantForms I M)) n

theorem total_wedge {m n : ℕ} {α β : equivariant I M}
    (ha : α ∈ totalDegree I M m) (hb : β ∈ totalDegree I M n) :
    α * β ∈ totalDegree I M (m+n) := by
  apply pure_mul _ _ ha hb
  intro i k a b sa sb p
  exact fibre_wedge (sa p) (sb p)

/-- Cannas, Homework 23.1(a), printed page 197, the displayed sign rule
for all elements of pure total degree. -/
theorem hw23_one_a {m n : ℕ} {α β : equivariant I M}
    (ha : α ∈ totalDegree I M m) (hb : β ∈ totalDegree I M n) :
    α * β = (-1:ℝ)^(m*n) • (β*α) :=
  pure_swap _ (sections_swap I M _) ha hb

#print axioms sections_swap
#print axioms total_wedge
#print axioms hw23_one_a

end CannasHarness.HW23
