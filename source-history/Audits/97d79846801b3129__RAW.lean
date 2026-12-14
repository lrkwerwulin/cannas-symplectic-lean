import CannasHarness.Chapter18ActualCotangentLocalGroupClock

set_option autoImplicit false
set_option warningAsError true
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : ℝ × E → E} {X : E → E} {U V : Set (ℝ × E)}

theorem raw_actual_cotangent_inverse_slices_form_local_clock
    (C : ActualLocalBaseClock F G X U V) (x : E) (p : E →L[ℝ] ℝ)
    (s t : ℝ) (hs : (s,x) ∈ U) (ht : (t,F (s,x)) ∈ U) (hts : (t+s,x) ∈ U) :
    let L := fun (z : E × (E →L[ℝ] ℝ)) (r : ℝ) =>
      (F (r,z.1), z.2.comp (fderiv ℝ (fun y : E => G (r,y)) (F (r,z.1))))
    L (x,p) (t+s) = L (L (x,p) s) t := by
  dsimp only
  have h := actual_lifted_clock_add C (z := (x,p)) hs ht hts
  have hA := actual_lift_eq_literal_inverse_slice C (z := (x,p)) hts
  have hB := actual_lift_eq_literal_inverse_slice C (z := (x,p)) hs
  have hC := actual_lift_eq_literal_inverse_slice C
    (z := liftedCotangentClock F G (x,p) s) (show (t,(liftedCotangentClock F G (x,p) s).1) ∈ U from ht)
  rw [hA,hC,hB] at h
  exact h

theorem raw_actual_open_clock_hamiltonian_trajectory_at_arbitrary_mark
    (C : ActualLocalBaseClock F G X U V) (x : E) (p : E →L[ℝ] ℝ)
    (s : ℝ) (hs : (s,x) ∈ U) (hm : ((0 : ℝ), F (s,x)) ∈ U) :
    let L := fun r : ℝ => (F (r,x), p.comp (fderiv ℝ (fun y : E => G (r,y)) (F (r,x))))
    let q := L s
    HasDerivAt L (X q.1, -q.2.comp (fderiv ℝ X q.1)) s ∧
      ∀ u : E × (E →L[ℝ] ℝ), u.2 (deriv L s).1 - (deriv L s).2 u.1 =
        fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) => z.2 (X z.1)) q u := by
  dsimp only
  let R := fun r : ℝ => (F (r,x), p.comp (fderiv ℝ (fun y : E => G (r,y)) (F (r,x))))
  have hc : ContinuousAt (fun r : ℝ => (r,x)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  have he : R =ᶠ[𝓝 s] liftedCotangentClock F G (x,p) := by
    filter_upwards [hc.tendsto.eventually (C.open_source.mem_nhds hs)] with r hr
    exact (actual_lift_eq_literal_inverse_slice C (z := (x,p)) hr).symm
  have hp : liftedCotangentClock F G (x,p) s = R s :=
    actual_lift_eq_literal_inverse_slice C (z := (x,p)) hs
  obtain ⟨hd,hv⟩ := actual_lifted_clock_trajectory C (z := (x,p)) hs hm
  rw [hp] at hd hv
  have hR := hv.congr_of_eventuallyEq he
  change HasDerivAt R (bookLiftVector X (R s)) s ∧
    ∀ u : E × (E →L[ℝ] ℝ), bookCanonical (deriv R s) u = fderiv ℝ (bookLiftHamiltonian X) (R s) u
  refine ⟨hR,?_⟩
  rw [hR.deriv]
  exact bookLiftVector_actual_hamiltonian hd

#print axioms raw_actual_cotangent_inverse_slices_form_local_clock
#print axioms raw_actual_open_clock_hamiltonian_trajectory_at_arbitrary_mark
