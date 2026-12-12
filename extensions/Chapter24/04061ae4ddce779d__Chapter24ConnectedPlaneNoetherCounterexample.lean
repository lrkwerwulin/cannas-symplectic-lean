import CannasHarness.Chapter24NativeSymplecticPlane
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24NoetherPlane
open Ch24NoetherCounterexample
local notation "τ" => Ch24NoetherCounterexample.flip

def signed (g : Two) (p : Plane) : Plane := if g = 1 then p else -p

/-- The actual finite group acts on the actual CONNECTED real symplectic
plane by id and minus-id, with genuine jointly native smooth action. -/
def signedAction : SmoothAction ZeroModel Two Plane Plane where
  action := signed
  one p := by simp [signed]
  mul g h p := by
    rcases two_cases g with rfl | rfl <;> rcases two_cases h with rfl | rfl <;>
      simp [signed,flip_ne_one,flip_mul_flip]
  smooth := by
    intro gp
    let F : Two × Plane → Plane := fun z => if gp.1 = 1 then z.2 else -z.2
    have hF : ContMDiff (𝓘(ℝ,ZeroModel).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞ F := by
      dsimp [F]
      split_ifs
      · exact contMDiff_snd
      · exact contMDiff_snd.neg
    have ho : IsOpen ((Prod.fst : Two × Plane → Two) ⁻¹' {gp.1}) :=
      (isOpen_discrete ({gp.1} : Set Two)).preimage continuous_fst
    have hm : gp ∈ (Prod.fst : Two × Plane → Two) ⁻¹' {gp.1} := rfl
    apply hF.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hm] with z hz
    have he : z.1 = gp.1 := hz
    change signed z.1 z.2 = if gp.1 = 1 then z.2 else -z.2
    simp only [signed,he]

theorem signedAction_symplectic : signedAction.IsSymplectic planeSymplectic := by
  intro g
  by_cases hg : g = 1
  · change Form.pullback (E := Plane) (fun p : Plane => if g = 1 then p else -p)
      planeSymplectic.form = planeSymplectic.form
    have he : (fun p : Plane => if g = 1 then p else -p) = id := by
      funext p
      exact if_pos hg
    exact (congrArg (fun f : Plane → Plane => Form.pullback (E := Plane) f planeSymplectic.form) he).trans plane_identity_preserves
  · change Form.pullback (E := Plane) (fun p : Plane => if g = 1 then p else -p)
      planeSymplectic.form = planeSymplectic.form
    have he : (fun p : Plane => if g = 1 then p else -p) = fun p => -p := by
      funext p
      exact if_neg hg
    exact (congrArg (fun f : Plane → Plane => Form.pullback (E := Plane) f planeSymplectic.form) he).trans plane_negation_preserves

def planeObservable (p : Plane) : ℝ := p.1

theorem planeObservable_smooth : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ planeObservable :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff

theorem planeObservable_not_invariant : ¬ signedAction.IsIntegralOfMotion planeObservable := by
  intro h
  have hh := h τ ((1,0) : Plane)
  change (if τ = 1 then ((1,0) : Plane) else -((1,0) : Plane)).1 = (1 : ℝ) at hh
  rw [if_neg flip_ne_one] at hh
  norm_num at hh

theorem plane_actual_zero_moment :
    IsMomentMap signedAction planeSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) :=
  zero_model_zero_isMomentMap signedAction planeSymplectic

theorem plane_actual_conservation :
    MomentMapConserved planeSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) planeObservable :=
  zero_map_conserved planeSymplectic planeObservable

theorem plane_dimension : Module.finrank ℝ Plane = 2 := by simp [Plane]
theorem plane_connected : ConnectedSpace Plane := inferInstance

/-- The actual Hamiltonian field is NONZERO: its native value is vertical
unit translation with the sign determined by i_X(dx wedge dy)=dx. -/
theorem plane_actual_hamiltonian_vector (p : Plane) :
    (show Plane from hamiltonianVector planeSymplectic planeObservable p) = (0,-1) := by
  apply (contractionEquiv planeSymplectic p).injective
  change (contractionEquiv planeSymplectic p)
    ((contractionEquiv planeSymplectic p).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  change (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) planeObservable p) (v 0) =
    planeArea (Fin.cons ((0,-1) : Plane) v)
  have hd : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) planeObservable p =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  change (show Plane →L[ℝ] ℝ from
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) planeObservable p) (v 0) = _
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L (v 0)) hd
  apply he.trans
  change (v 0).1 = 0 * (v 0).2 - (v 0).1 * (-1)
  ring

/-- Each real initial point has an actual all-time nonconstant native
Hamiltonian trajectory, not an assumed existence witness. -/
theorem plane_actual_global_trajectory (p : Plane) :
    IsMIntegralCurve (I := 𝓘(ℝ,Plane)) (fun t : ℝ => (p.1,p.2-t))
      (hamiltonianVector planeSymplectic planeObservable) := by
  intro t
  have hd := (hasDerivAt_const t p.1).hasFDerivAt.prodMk
    ((hasDerivAt_const t p.2).sub (hasDerivAt_id t)).hasFDerivAt
  have hd' : HasFDerivAt (fun s : ℝ => (p.1,p.2-s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0,-1) : Plane)) t := by
    apply hd.congr_fderiv
    ext <;> simp
  change HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (fun s : ℝ => (p.1,p.2-s)) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      (show Plane from hamiltonianVector planeSymplectic planeObservable (p.1,p.2-t)))
  have he := congrArg (fun q : Plane =>
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (fun s : ℝ => (p.1,p.2-s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight q))
    (plane_actual_hamiltonian_vector (p.1,p.2-t))
  apply he.mpr
  exact hasMFDerivAt_iff_hasFDerivAt.mpr hd'


/-- Literal24.1 is false even on the ACTUAL CONNECTED positive-dimensional
standard symplectic plane. The issue is disconnected G, not a zero-
dimensional or disconnected-M artifact. All geometry and moment/action
properties are native constructions, not hypotheses. -/
theorem literalNoether24_1_connected_plane_refuted :
    ¬ noetherPrintedStatement signedAction planeSymplectic
      (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) planeObservable := by
  intro h
  exact planeObservable_not_invariant ((h signedAction_symplectic plane_actual_zero_moment
    planeObservable_smooth).mpr plane_actual_conservation)

#print axioms signedAction
#print axioms signedAction_symplectic
#print axioms planeObservable_smooth
#print axioms planeObservable_not_invariant
#print axioms plane_actual_zero_moment
#print axioms plane_actual_conservation
#print axioms plane_dimension
#print axioms plane_connected
#print axioms plane_actual_hamiltonian_vector
#print axioms plane_actual_global_trajectory
#print axioms literalNoether24_1_connected_plane_refuted
end CannasHarness.Smooth.Ch24NoetherPlane
