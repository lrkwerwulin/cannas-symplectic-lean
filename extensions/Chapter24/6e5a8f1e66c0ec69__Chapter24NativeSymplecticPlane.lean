import CannasHarness.Chapter24ActualFiniteNoetherCounterexample
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology Matrix
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24NoetherPlane
abbrev Plane := ℝ × ℝ

def planeArea : Plane [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2
  map_update_add' := by
    intro _inst v i x y
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro _inst v i c x
    fin_cases i <;> simp [Function.update,smul_eq_mul] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      rw [hv]
      ring
    · change v 1 = v 0 at hv
      rw [hv]
      ring
    · exact False.elim (hij rfl)
  cont := by fun_prop

/-- Native standard area, not a supplied symplectic-form witness. -/
theorem planeArea_pair (u v : Plane) : planeArea ![u,v] = u.1*v.2-v.1*u.2 := rfl

theorem planeArea_inChart (p x : Plane) :
    Form.inChart (fun _ : Plane => planeArea) p x = planeArea := by
  change planeArea.compContinuousLinearMap (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (id : Plane → Plane) x) = planeArea
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def planeSymplectic : SymplecticForm Plane Plane where
  form _ := planeArea
  isSymplectic := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      apply (contDiffOn_const (c := planeArea)).congr
      intro x _hx
      exact planeArea_inChart p x
    · intro p x _hx
      have h : Form.inChart (fun _ : Plane => planeArea) p = fun _ => planeArea :=
        funext (planeArea_inChart p)
      rw [h]
      simp only [extDerivWithin, fderivWithin_const_apply]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ Plane ℝ).map_zero
    · intro p u hu
      let z : Plane := u
      have hz (v : Plane) : z.1*v.2-v.1*z.2 = 0 := hu v
      change z = (0 : Plane)
      apply Prod.ext
      · have h := hz (0,1)
        simpa using h
      · have h := hz (1,0)
        simpa using h

theorem plane_identity_preserves :
    Form.pullback (E := Plane) (id : Plane → Plane) planeSymplectic.form = planeSymplectic.form := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change planeArea ((mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (id : Plane → Plane) p) ∘ v) = planeArea v
  rw [mfderiv_id]
  rfl

theorem plane_negation_preserves :
    Form.pullback (E := Plane) (fun p : Plane => -p) planeSymplectic.form = planeSymplectic.form := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let u : Fin 2 → Plane := fun i => show Plane from v i
  have hd : (show Plane →L[ℝ] Plane from mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (fun q : Plane => -q) p) =
      -(ContinuousLinearMap.id ℝ Plane) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id p).neg.fderiv
  change planeArea ((show Plane →L[ℝ] Plane from
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (fun q : Plane => -q) p) ∘ u) = planeArea u
  have ht := congrArg (fun L : Plane →L[ℝ] Plane => planeArea ((L : Plane → Plane) ∘ u)) hd
  apply ht.trans
  change (-(u 0).1) * (-(u 1).2) - (-(u 1).1) * (-(u 0).2) = (u 0).1*(u 1).2-(u 1).1*(u 0).2
  ring

#print axioms planeArea
#print axioms planeArea_pair
#print axioms planeArea_inChart
#print axioms planeSymplectic
#print axioms plane_identity_preserves
#print axioms plane_negation_preserves
end CannasHarness.Smooth.Ch24NoetherPlane
