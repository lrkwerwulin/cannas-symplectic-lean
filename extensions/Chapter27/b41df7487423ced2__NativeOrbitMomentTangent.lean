import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace CannasHarness.NativeOrbitMomentTangent

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

variable (B : E →ₗ[ℝ] Module.Dual ℝ E)

/-- Symplectic perpendicular with the free vector in the first slot. -/
def perp (W : Submodule ℝ E) : Submodule ℝ E :=
  W.dualAnnihilator.comap B

theorem mem_perp_iff {W : Submodule ℝ E} {v : E} :
    v ∈ perp B W ↔ ∀ w ∈ W, B v w = 0 :=
  Submodule.mem_dualAnnihilator (B v)

variable (A : L →L[ℝ] E) (D : E →L[ℝ] (L →L[ℝ] ℝ))

/-- For the fixed momentum convention, the actual derivative annihilates
a tangent vector exactly when it pairs trivially with the orbit tangent. -/
theorem ker_eq_perp_orbit
    (hHam : ∀ v ξ, D v ξ = B v (A ξ)) :
    LinearMap.ker D.toLinearMap = perp B (LinearMap.range A.toLinearMap) := by
  ext v
  rw [LinearMap.mem_ker, mem_perp_iff]
  constructor
  · intro hv w hw
    obtain ⟨ξ, rfl⟩ := hw
    exact (hHam v ξ).symm.trans (congrArg (fun k : L →L[ℝ] ℝ => k ξ) hv)
  · intro hv
    apply ContinuousLinearMap.ext
    intro ξ
    exact (hHam v ξ).trans (hv (A ξ) ⟨ξ,rfl⟩)

/-- Work in a genuine local real chart at a not necessarily fixed point.
The map 'orbit' is the local angle orbit; both linear maps used below
are its derivative and the derivative of the actual moment map. -/
theorem infinitesimal_orbit_in_moment_kernel
    (orbit : L → E) (μ : E → (L →L[ℝ] ℝ))
    (hA : HasFDerivAt orbit A 0) (hD : HasFDerivAt μ D (orbit 0))
    (hinv : ∀ᶠ t in nhds (0 : L), μ (orbit t) = μ (orbit 0)) :
    LinearMap.range A.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
  have hf := hD.comp 0 hA
  have hzero : HasFDerivAt (fun t : L => μ (orbit t)) 0 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (μ (orbit 0)) (0 : L)).congr_of_eventuallyEq hinv
  have hd : D.comp A = 0 := hf.unique hzero
  rintro _ ⟨ξ, rfl⟩
  exact LinearMap.mem_ker.mpr (congrArg (fun f : L →L[ℝ] (L →L[ℝ] ℝ) => f ξ) hd)

/-- Invariance of the momentum along the local orbit gives an isotropic
subspace for the actual infinitesimal orbit. -/
theorem actual_orbit_isotropic
    (orbit : L → E) (μ : E → (L →L[ℝ] ℝ))
    (hA : HasFDerivAt orbit A 0) (hD : HasFDerivAt μ D (orbit 0))
    (hinv : ∀ᶠ t in nhds (0 : L), μ (orbit t) = μ (orbit 0))
    (hHam : ∀ v ξ, D v ξ = B v (A ξ)) :
    LinearMap.range A.toLinearMap ≤ perp B (LinearMap.range A.toLinearMap) := by
  rw [← ker_eq_perp_orbit B A D hHam]
  exact infinitesimal_orbit_in_moment_kernel A D orbit μ hA hD hinv

/-- True double perpendicular from a nondegenerate skew form: the native
dual theorem is applied to the actual annihilator, not a dimension count
for a hypothetical slice. -/
theorem perp_perp [FiniteDimensional ℝ E] (hB : Function.Injective B)
    (hskew : ∀ x y, B x y = -(B y x)) (W : Submodule ℝ E) :
    perp B (perp B W) = W := by
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).mp hB
  ext x
  constructor
  · intro hx
    have hx' := (mem_perp_iff B).mp hx
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W),
      Submodule.mem_dualCoannihilator]
    intro φ hφ
    obtain ⟨y, rfl⟩ := hs φ
    have hy : y ∈ perp B W := hφ
    rw [hskew, hx' y hy, neg_zero]
  · intro hx
    apply (mem_perp_iff B).mpr
    intro y hy
    rw [hskew, (mem_perp_iff B).mp hy x hx, neg_zero]

/-- The null vectors on the actual momentum derivative kernel are precisely
the actual infinitesimal orbit vectors. This identifies the linear slice
radical without assuming an orbit normal-form or slice theorem. -/
theorem moment_kernel_radical_is_orbit [FiniteDimensional ℝ E]
    (hB : Function.Injective B) (hskew : ∀ x y, B x y = -(B y x))
    (hHam : ∀ v ξ, D v ξ = B v (A ξ))
    (hiso : LinearMap.range A.toLinearMap ≤ perp B (LinearMap.range A.toLinearMap)) :
    LinearMap.ker D.toLinearMap ⊓ perp B (LinearMap.ker D.toLinearMap) =
      LinearMap.range A.toLinearMap := by
  rw [ker_eq_perp_orbit B A D hHam, perp_perp B hB hskew, inf_eq_right.mpr hiso]

end CannasHarness.NativeOrbitMomentTangent
