import CannasHarness.NativeTorusWeightOrthogonality
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open Complex
open scoped ComplexConjugate

namespace CannasHarness.NativeCommonWeightLines
open NativeTorusInfinitesimal (angleOperator generators_commute)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Actual eigensubmodule; no spectral-theorem import is needed for its
invariance under other commuting generators. -/
def eigenSubspace (T : E →L[ℂ] E) (a : ℂ) : Submodule ℂ E where
  carrier := {v | T v = a • v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change T x = a • x at hx
    change T y = a • y at hy
    change T (x + y) = a • (x + y)
    rw [map_add, smul_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change T x = a • x at hx
    change T (c • x) = a • (c • x)
    rw [map_smul, hx, smul_comm]

theorem eigenSubspace_invariant (T S : E →L[ℂ] E) (a : ℂ)
    (h : ∀ x, T (S x) = S (T x)) :
    Set.MapsTo S (eigenSubspace T a) (eigenSubspace T a) := by
  intro x hx
  change T x = a • x at hx
  change T (S x) = a • S x
  rw [h, hx, map_smul]

/-- A skew-Hermitian generator has purely imaginary eigenvalue on
a nonzero vector; the Hermitian identity is explicitly a premise. -/
theorem skew_eigenvalue_real_zero (T : E →L[ℂ] E)
    (hT : ∀ x y, inner ℂ (T x) y + inner ℂ x (T y) = 0)
    (a : ℂ) (x : E) (hx : x ≠ 0) (he : T x = a • x) :
    a.re = 0 := by
  have h := hT x x
  rw [he, inner_smul_left, inner_smul_right, ← add_mul] at h
  have hn : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx
  have h' := (mul_eq_zero.mp h).resolve_right hn
  have hr := congrArg Complex.re h'
  simp at hr
  linarith

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G]
  [NormedSpace ℝ E]
variable (ρ : G →* (E ≃L[ℝ] E)) (q : L →+ Additive G)
  (D : L →L[ℝ] (E →L[ℝ] E))
  (T : L → E →L[ℂ] E) (hT : ∀ ξ x, T ξ x = D ξ x)

include hT in
/-- The complex realizations of the actual infinitesimal action preserve
one another's eigenspaces. This does not assume their simultaneous
diagonalization or an orthonormal eigenbasis. -/
theorem actual_generators_preserve_eigenspaces
    (hD : HasFDerivAt (angleOperator ρ q) D 0) (ξ η : L) (a : ℂ) :
    Set.MapsTo (T η) (eigenSubspace (T ξ) a) (eigenSubspace (T ξ) a) := by
  apply eigenSubspace_invariant
  intro x
  simp only [hT]
  exact congrArg (fun A : E →L[ℝ] E => A x) (generators_commute ρ q D hD ξ η).eq

variable [IsScalarTower ℝ ℂ E]

include hT in
/-- On a true common eigenline, a complex realization of the same
real-linear derivative gives a *linear real* weight. -/
theorem actual_common_eigenline_weight
    (hskew : ∀ ξ x y, inner ℂ (T ξ x) y + inner ℂ x (T ξ y) = 0)
    (v : E) (hv : v ≠ 0) (μ : L → ℂ) (hμ : ∀ ξ, T ξ v = μ ξ • v) :
    ∃ w : L →ₗ[ℝ] ℝ, ∀ ξ, D ξ v = ((w ξ : ℂ) * Complex.I) • v := by
  have hDμ (ξ : L) : D ξ v = μ ξ • v := (hT ξ v).symm.trans (hμ ξ)
  have ha (ξ η : L) : μ (ξ + η) = μ ξ + μ η := by
    apply smul_left_injective ℂ hv
    change μ (ξ + η) • v = (μ ξ + μ η) • v
    rw [← hDμ, add_smul, map_add, _root_.add_apply, hDμ, hDμ]
  have hs (r : ℝ) (ξ : L) : μ (r • ξ) = (r : ℂ) * μ ξ := by
    apply smul_left_injective ℂ hv
    change μ (r • ξ) • v = ((r : ℂ) * μ ξ) • v
    rw [← hDμ, map_smul, _root_.smul_apply, hDμ, ← smul_assoc]
    rfl
  let w : L →ₗ[ℝ] ℝ :=
    { toFun := fun ξ => (μ ξ).im
      map_add' := by intro ξ η; rw [ha, Complex.add_im]
      map_smul' := by intro r ξ; rw [hs]; simp [Complex.mul_im, smul_eq_mul] }
  refine ⟨w, fun ξ => ?_⟩
  have hre := skew_eigenvalue_real_zero (T ξ) (hskew ξ) (μ ξ) v hv (hμ ξ)
  have hw : μ ξ = (w ξ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im, hre]
  exact (hDμ ξ).trans (congrArg (fun z : ℂ => z • v) hw)

end CannasHarness.NativeCommonWeightLines
