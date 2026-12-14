import CannasHarness.Chapter18ActualLocalCotangentLiftClock
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

/-! Cannas §18.1 unnumbered cotangent lift: same-clock local composition
and genuine integral curve at an arbitrary admissible time. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only actual base-flow data. Neither cotangent composition, cotangent
smoothness, a cotangent vector field nor its derivative is a supplied field. -/
structure ActualLocalBaseClock (F G : ℝ × E → E) (X : E → E)
    (U V : Set (ℝ × E)) : Prop where
  open_source : IsOpen U
  open_target : IsOpen V
  smooth_forward : ContDiffOn ℝ 2 F U
  smooth_backward : ContDiffOn ℝ 2 G V
  maps_forward : MapsTo (markedClockMap F) U V
  maps_backward : MapsTo (markedClockMap G) V U
  left_identity : ∀ z ∈ U, G (markedClockMap F z) = z.2
  right_identity : ∀ z ∈ V, F (markedClockMap G z) = z.2
  initial : ∀ y : E, ((0 : ℝ),y) ∈ U → F (0,y) = y
  velocity_at_zero : ∀ y : E, ((0 : ℝ),y) ∈ U →
    HasDerivAt (fun t => F (t,y)) (X y) 0
  base_add : ∀ (s t : ℝ) (x : E), (s,x) ∈ U → (t,F (s,x)) ∈ U →
    (t+s,x) ∈ U → F (t+s,x) = F (t,F (s,x))

variable {F G : ℝ × E → E} {X : E → E} {U V : Set (ℝ × E)}
variable (C : ActualLocalBaseClock F G X U V)

private theorem actual_base_slice_FDeriv {F : ℝ × E → E} {U : Set (ℝ × E)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {t : ℝ} {x : E} (hx : (t,x) ∈ U) :
    HasFDerivAt (fun y : E => F (t,y)) (spatial F (t,x)) x :=
  spatial_hasFDerivAt_slice (((hF (t,x) hx).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by norm_num))

include C

/-- Differentiate the genuinely admissible flow concatenation in its
spatial slot. The three open-domain tests remain valid near this point. -/
theorem actual_spatial_base_add {s t : ℝ} {x : E}
    (hs : (s,x) ∈ U) (ht : (t,F (s,x)) ∈ U) (hts : (t+s,x) ∈ U) :
    spatial F (t+s,x) = (spatial F (t,F (s,x))).comp (spatial F (s,x)) := by
  have hA := actual_base_slice_FDeriv C.open_source C.smooth_forward hs
  have hB := actual_base_slice_FDeriv C.open_source C.smooth_forward ht
  have hAB := actual_base_slice_FDeriv C.open_source C.smooth_forward hts
  have hs₁ : ContinuousAt (fun y : E => (s,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have ht₁ : ContinuousAt (fun y : E => (t,F (s,y))) x :=
    continuousAt_const.prodMk hA.continuousAt
  have hts₁ : ContinuousAt (fun y : E => (t+s,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have heq : (fun y : E => F (t+s,y)) =ᶠ[𝓝 x] fun y => F (t,F (s,y)) := by
    filter_upwards [hs₁.tendsto.eventually (C.open_source.mem_nhds hs),
      ht₁.tendsto.eventually (C.open_source.mem_nhds ht),
      hts₁.tendsto.eventually (C.open_source.mem_nhds hts)] with y hys hyt hyts
    exact C.base_add s t y hys hyt hyts
  have hc := (hB.comp x hA).congr_of_eventuallyEq heq
  exact hAB.fderiv.symm.trans hc.fderiv

theorem actual_inverse_left_spatial {t : ℝ} {x : E} (h : (t,x) ∈ U) :
    (spatial G (t,F (t,x))).comp (spatial F (t,x)) = ContinuousLinearMap.id ℝ E :=
  actual_inverse_spatial_comp C.open_source C.open_target
    C.smooth_forward C.smooth_backward C.maps_forward C.left_identity h

theorem actual_inverse_right_spatial {t : ℝ} {x : E} (h : (t,x) ∈ U) :
    (spatial F (t,x)).comp (spatial G (t,F (t,x))) = ContinuousLinearMap.id ℝ E := by
  have h' := actual_inverse_spatial_comp C.open_target C.open_source
    C.smooth_backward C.smooth_forward C.maps_backward C.right_identity (C.maps_forward h)
  have hk : G (t,F (t,x)) = x := C.left_identity _ h
  change (spatial F (t,G (t,F (t,x)))).comp (spatial G (t,F (t,x))) =
    ContinuousLinearMap.id ℝ E at h'
  rwa [hk] at h'

omit C in
private theorem actual_inverse_comp_unique
    {A B As At Bs Bt : E →L[ℝ] E}
    (hA : A = At.comp As) (hr : A.comp B = ContinuousLinearMap.id ℝ E)
    (hs : Bs.comp As = ContinuousLinearMap.id ℝ E)
    (ht : Bt.comp At = ContinuousLinearMap.id ℝ E) :
    B = Bs.comp Bt := by
  ext v
  have hv₀ := congrArg (fun l : E →L[ℝ] E => l v) hr
  change A (B v) = v at hv₀
  rw [hA] at hv₀
  have hv₁ := congrArg (fun l : E →L[ℝ] E => l (B v)) hs
  change Bs (As (B v)) = B v at hv₁
  have hv₂ := congrArg (fun l : E →L[ℝ] E => l (As (B v))) ht
  change Bt (At (As (B v))) = As (B v) at hv₂
  change B v = Bs (Bt v)
  calc
    _ = Bs (As (B v)) := hv₁.symm
    _ = Bs (Bt (At (As (B v)))) := congrArg Bs hv₂.symm
    _ = _ := congrArg (fun y : E => Bs (Bt y)) hv₀

theorem actual_inverse_spatial_add {s t : ℝ} {x : E}
    (hs : (s,x) ∈ U) (ht : (t,F (s,x)) ∈ U) (hts : (t+s,x) ∈ U) :
    spatial G (t+s,F (t+s,x)) =
      (spatial G (s,F (s,x))).comp (spatial G (t,F (t,F (s,x)))) :=
  actual_inverse_comp_unique
    (actual_spatial_base_add C hs ht hts)
    (actual_inverse_right_spatial C hts)
    (actual_inverse_left_spatial C hs)
    (actual_inverse_left_spatial C ht)

theorem actual_lift_eq_literal_inverse_slice {t : ℝ} {z : Phase E} (h : (t,z.1) ∈ U) :
    liftedCotangentClock F G z t =
      (F (t,z.1),z.2.comp (fderiv ℝ (fun y : E => G (t,y)) (F (t,z.1)))) := by
  have hG := actual_base_slice_FDeriv C.open_target C.smooth_backward (C.maps_forward h)
  change (F (t,z.1),z.2.comp (spatial G (t,F (t,z.1)))) = _
  rw [hG.fderiv]

/-- The genuine induced local group law, with no extension outside the
open source or the actual time domain. -/
theorem actual_lifted_clock_add {s t : ℝ} {z : Phase E}
    (hs : (s,z.1) ∈ U) (ht : (t,F (s,z.1)) ∈ U) (hts : (t+s,z.1) ∈ U) :
    liftedCotangentClock F G z (t+s) =
      liftedCotangentClock F G (liftedCotangentClock F G z s) t := by
  refine Prod.ext (C.base_add s t z.1 hs ht hts) ?_
  change z.2.comp (spatial G (t+s,F (t+s,z.1))) =
    (z.2.comp (spatial G (s,F (s,z.1)))).comp (spatial G (t,F (t,F (s,z.1))))
  rw [actual_inverse_spatial_add C hs ht hts]
  rfl

/-- The field is evaluated at the same moved covector and the same
actual time. For this comparison that base point has an admissible zero
mark, as happens on the true local-flow domain. -/
theorem actual_lifted_clock_trajectory {z : Phase E} {s : ℝ} (hs : (s,z.1) ∈ U)
    (hzero : ((0 : ℝ), F (s,z.1)) ∈ U) :
    DifferentiableAt ℝ X (liftedCotangentClock F G z s).1 ∧
      HasDerivAt (liftedCotangentClock F G z)
        (bookLiftVector X (liftedCotangentClock F G z s)) s := by
  let z' := liftedCotangentClock F G z s
  have hzero' : ((0 : ℝ),z'.1) ∈ U := hzero
  obtain ⟨hd,_,hL⟩ := actual_local_lift_generator C.open_source C.open_target
    C.smooth_forward C.smooth_backward C.maps_forward C.left_identity
    C.initial C.velocity_at_zero z'.1 z'.2 hzero'
  have he : (z'.1,z'.2) = z' := rfl
  rw [he] at hL
  have hshift : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
  have hL' : HasDerivAt (fun t => liftedCotangentClock F G z' (t-s))
      (bookLiftVector X z') s := by
    simpa only [Function.comp_def,one_smul] using hL.scomp_of_eq s hshift (sub_self s).symm
  have hsC : ContinuousAt (fun t : ℝ => (t,z.1)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hmC : ContinuousAt (fun t : ℝ => (t-s,z'.1)) s :=
    hshift.continuousAt.prodMk continuousAt_const
  have hm₀ : (s-s,z'.1) ∈ U := by simpa only [sub_self] using hzero'
  have hEv : liftedCotangentClock F G z =ᶠ[𝓝 s]
      fun t => liftedCotangentClock F G z' (t-s) := by
    filter_upwards [hsC.tendsto.eventually (C.open_source.mem_nhds hs),
      hmC.tendsto.eventually (C.open_source.mem_nhds hm₀)] with t ht ht'
    have hts : ((t-s)+s,z.1) ∈ U := by
      rw [sub_add_cancel]
      exact ht
    simpa only [sub_add_cancel] using actual_lifted_clock_add C hs ht' hts
  exact ⟨hd,hL'.congr_of_eventuallyEq hEv⟩

theorem actual_lifted_clock_is_hamiltonian_at_mark {z : Phase E} {s : ℝ}
    (hs : (s,z.1) ∈ U) (hzero : ((0 : ℝ), F (s,z.1)) ∈ U) :
    let q := liftedCotangentClock F G z s
    let W := deriv (liftedCotangentClock F G z) s
    (∀ u : Phase E, bookCanonical W u = fderiv ℝ (bookLiftHamiltonian X) q u) ∧
      bookTautological q W = bookLiftHamiltonian X q := by
  obtain ⟨hd,hv⟩ := actual_lifted_clock_trajectory C hs hzero
  dsimp only
  rw [hv.deriv]
  exact ⟨bookLiftVector_actual_hamiltonian hd,
    (bookLiftHamiltonian_eq_tautological X (liftedCotangentClock F G z s)).symm⟩

#print axioms actual_spatial_base_add
#print axioms actual_inverse_left_spatial
#print axioms actual_inverse_right_spatial
#print axioms actual_inverse_spatial_add
#print axioms actual_lift_eq_literal_inverse_slice
#print axioms actual_lifted_clock_add
#print axioms actual_lifted_clock_trajectory
#print axioms actual_lifted_clock_is_hamiltonian_at_mark
end CannasHarness.Smooth.Ch18ActualCotangentLift
