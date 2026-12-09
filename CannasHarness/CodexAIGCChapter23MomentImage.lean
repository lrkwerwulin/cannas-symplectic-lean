import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Cannas da Silva §23.2 physical PDF150:b002–003, image identity:
the range of the actual moment differential is the annihilator of the
kernel of the actual infinitesimal orbit map. No embedded stabilizer
manifold or its Lie algebra identification is assumed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23MomentImage

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def orbitLinear (ψ : SmoothAction D G E M) (p : M) : D →ₗ[ℝ] E :=
  (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1).toLinearMap

def momentLinear (μ : M → D →L[ℝ] ℝ) (p : M) : E →L[ℝ] (D →L[ℝ] ℝ) :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p

omit [FiniteDimensional ℝ D] in
private theorem moment_apply (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) (u : E) (X : D) :
    momentLinear μ p u X = w.form.eval₂ p (orbitLinear ψ p X) u := by
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hL : MDifferentiableAt 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) L (μ p) :=
    L.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp p hL (h.smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, L.fderiv] at hd
  have he := congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hd
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p u = momentLinear μ p u X at he
  exact he.symm.trans (h.hamiltonian X p u)

private theorem eval_reverse (w : SymplecticForm E M) (p : M) (x y : E) :
    w.form.eval₂ p x y = -w.form.eval₂ p y x := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  have h := A.toAlternatingMap.map_swap (v := ![y,x]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![y,x] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change A ![x,y] = -A ![y,x]
  change A ((![y,x] : Fin 2 → E) ∘ Equiv.swap 0 1) = -A ![y,x] at h
  rw [he] at h
  exact h

omit [FiniteDimensional ℝ D] in
/-- The exact image formula in the continuous dual, with the stabilizer
infinitesimal subspace modeled by the kernel of the true orbit differential. -/
theorem moment_range_iff_annihilates_orbit_kernel
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) (ξ : D →L[ℝ] ℝ) :
    ξ ∈ (momentLinear (E := E) μ p).range ↔
      ξ.toLinearMap ∈ (LinearMap.ker (orbitLinear ψ p)).dualAnnihilator := by
  constructor
  · rintro ⟨u,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro X hX
    have hz : orbitLinear ψ p X = 0 := hX
    change (momentLinear (E := E) μ p u) X = 0
    rw [moment_apply ψ w μ h p u X, hz]
    change (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![(0 : E),u] = 0
    exact (w.form p).map_coord_zero 0 rfl
  · intro hξ
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hξ
    obtain ⟨φ,hφ⟩ := hξ
    let F : E [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (-φ).toContinuousLinearMap
    obtain ⟨u,hu⟩ := (contractionEquiv w p).surjective F
    refine ⟨u, ?_⟩
    apply ContinuousLinearMap.ext
    intro X
    have hv := congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ ↦ A ![orbitLinear ψ p X]) hu
    change w.form.eval₂ p u (orbitLinear ψ p X) = -φ (orbitLinear ψ p X) at hv
    have he : φ (orbitLinear ψ p X) = ξ X := congrArg (fun A : Module.Dual ℝ D ↦ A X) hφ
    change momentLinear (E := E) μ p u X = ξ X
    rw [moment_apply ψ w μ h p u X, eval_reverse, hv, neg_neg, he]

/-- The native regular point criterion in the infinitesimal orbit model.
The geometric locally-free interpretation is a separate step. -/
theorem moment_surjective_iff_orbit_injective
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) :
    Function.Surjective (momentLinear (E := E) μ p) ↔
      Function.Injective (orbitLinear ψ p) := by
  rw [← LinearMap.dualMap_surjective_iff]
  constructor
  · intro hμ ξ
    let c : D →L[ℝ] ℝ := ξ.toContinuousLinearMap
    have hc : c ∈ (momentLinear (E := E) μ p).range := hμ c
    have ha := (moment_range_iff_annihilates_orbit_kernel ψ w μ h p c).mp hc
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ha
    exact ha
  · intro hD c
    have ha : c.toLinearMap ∈ (orbitLinear ψ p).ker.dualAnnihilator := by
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact hD c.toLinearMap
    exact (moment_range_iff_annihilates_orbit_kernel ψ w μ h p c).mpr ha

#print axioms moment_surjective_iff_orbit_injective
#print axioms orbitLinear
#print axioms momentLinear
#print axioms moment_range_iff_annihilates_orbit_kernel
end CannasHarness.Smooth.Ch23MomentImage
