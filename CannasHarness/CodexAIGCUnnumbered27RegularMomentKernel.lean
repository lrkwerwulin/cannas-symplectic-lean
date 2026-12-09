import CannasHarness.CodexAIGCUnnumbered27OrbitIsotropic
import CannasHarness.CodexAIGCChapter13Triples
import CannasHarness.Expansion3000.Orthogonal

/-! At a regular point of a half-dimensional abelian moment map, the actual
tangent kernel is Lagrangian. No claims about level manifolds or action-angle charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27RegularMomentKernel

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The native symplectic pairing viewed as a bilinear form through the
already checked tangent musical equivalence. -/
def nativeBilin (w : SymplecticForm E M) (p : M) : LinearMap.BilinForm ℝ E :=
  (ch13TangentSymplecticFlat w p).toLinearMap

@[simp] theorem nativeBilin_apply (w : SymplecticForm E M) (p : M) (u v : E) :
    nativeBilin w p u v = Form.eval₂ w.form p u v := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![v]) (e.apply_symm_apply (A.curryLeft u))
  exact h

private theorem nativeBilin_skew (w : SymplecticForm E M) (p : M) (u v : E) :
    nativeBilin w p u v = -nativeBilin w p v u := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  have h := A.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
  have h' : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  change A (![u,v] ∘ Equiv.swap 0 1) = -A ![u,v] at h
  rw [h'] at h
  rw [nativeBilin_apply, nativeBilin_apply]
  change A ![u,v] = -A ![v,u]
  linarith

/-- Pointwise, the actual moment differential's kernel is the left
symplectic orthogonal of the actual infinitesimal orbit image. -/
theorem ker_eq_orthogonal_of_orbit
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).ker =
      Linear.orthogonal (nativeBilin w p) (ch27InfinitesimalOrbit ψ p) := by
  ext U
  rw [ch27MomentKernel_iff_orbitOrthogonal ψ w μ h p U, Linear.mem_orthogonal]
  constructor <;> intro hu V hv
  · change nativeBilin w p (U : E) (V : E) = 0
    calc
      _ = -nativeBilin w p (V : E) (U : E) := nativeBilin_skew w p (U : E) (V : E)
      _ = 0 := by rw [nativeBilin_apply, hu V hv, neg_zero]
  · have hh : nativeBilin w p (U : E) (V : E) = 0 := hu V hv
    have hneg : -Form.eval₂ w.form p V U = nativeBilin w p (U : E) (V : E) :=
      (congrArg Neg.neg (nativeBilin_apply w p (V : E) (U : E))).symm.trans
        (nativeBilin_skew w p (U : E) (V : E)).symm
    exact neg_eq_zero.mp (hneg.trans hh)

/-- For any abelian group action, regularity of the actual moment map at
p and the half-dimension assumption imply that the actual tangent kernel
is Lagrangian. The conclusion is purely on the specified tangent fiber. -/
theorem ker_lagrangian_of_regular_halfDimensional
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M)
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p))
    (hdim : 2 * Module.finrank ℝ D = Module.finrank ℝ E) :
    Linear.IsLagrangian (nativeBilin w p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).ker := by
  let A := nativeBilin w p
  have hbij : Function.Bijective A := (ch13TangentSymplecticFlat w p).bijective
  let K := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).ker
  have hK : K = Linear.orthogonal A (ch27InfinitesimalOrbit ψ p) :=
    ker_eq_orthogonal_of_orbit ψ w μ h p
  apply (Linear.isLagrangian_iff_isCoisotropic_finrank (nativeBilin_skew w p) hbij).mpr
  constructor
  · change Linear.orthogonal A K ≤ K
    rw [hK, Linear.double_orthogonal (nativeBilin_skew w p) hbij, ← hK]
    exact ch27InfinitesimalOrbit_le_momentKernel ψ w μ h p
  · let L : E →ₗ[ℝ] (D →L[ℝ] ℝ) := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).toLinearMap
    have hrange := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hreg, finrank_top] at hrange
    have hdual : Module.finrank ℝ (D →L[ℝ] ℝ) = Module.finrank ℝ D := by
      rw [← (LinearMap.toContinuousLinearMap : Module.Dual ℝ D ≃ₗ[ℝ] (D →L[ℝ] ℝ)).finrank_eq,
        Subspace.dual_finrank_eq]
    rw [hdual] at hrange
    change 2 * Module.finrank ℝ L.ker = Module.finrank ℝ E
    omega

#print axioms nativeBilin_apply
#print axioms ker_eq_orthogonal_of_orbit
#print axioms ker_lagrangian_of_regular_halfDimensional

end CannasHarness.Smooth.Ch27RegularMomentKernel
