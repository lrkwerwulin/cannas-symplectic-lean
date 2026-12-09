import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27HessianComplementEquiv

variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Identify any transverse coordinate with the old complementary subspace
by projecting along the exact horizontal image. -/
noncomputable def verticalProjectionEquiv (L : (E × V) ≃L[ℝ] X)
    (W K : Submodule ℝ X) (hWK : IsCompl W K)
    (hK : ∀ x : X, x ∈ K ↔ ∃ a : E, L (a,0) = x) : V ≃ₗ[ℝ] W where
  toFun v := W.projectionOnto K hWK (L (0,v))
  invFun w := (L.symm (w : X)).2
  map_add' v w :=
    ((W.projectionOnto K hWK).comp (L.toContinuousLinearMap.toLinearMap.comp
      (ContinuousLinearMap.inr ℝ E V).toLinearMap)).map_add v w
  map_smul' t v :=
    ((W.projectionOnto K hWK).comp (L.toContinuousLinearMap.toLinearMap.comp
      (ContinuousLinearMap.inr ℝ E V).toLinearMap)).map_smul t v
  left_inv v := by
    have hd := W.sub_projection_mem hWK (L (0,v))
    obtain ⟨a,ha⟩ := (hK _).mp hd
    have hb : L (0,v) = L (a,0) + W.projection K hWK (L (0,v)) := by
      rw [ha, sub_add_cancel]
    have hh := congrArg (fun x : X ↦ (L.symm x).2) hb
    simpa only [map_add, Prod.snd_add, ContinuousLinearEquiv.symm_apply_apply,
      zero_add, W.projection_apply] using hh.symm
  right_inv w := by
    rcases hn : L.symm (w : X) with ⟨a,v⟩
    have hp : W.projectionOnto K hWK (L (a,0)) = 0 :=
      W.projectionOnto_apply_of_mem_right hWK ((hK _).mpr ⟨a,rfl⟩)
    have hn' : L (a,v) = w := by rw [← hn, L.apply_symm_apply]
    have hs : (a,v) = (a,0) + (0,v) := by simp
    have hh := congrArg (W.projectionOnto K hWK) hn'
    rw [hs, map_add, map_add, hp, zero_add, W.projectionOnto_apply_left] at hh
    simpa only [hn] using hh

end CannasHarness.Smooth.Ch27HessianComplementEquiv
