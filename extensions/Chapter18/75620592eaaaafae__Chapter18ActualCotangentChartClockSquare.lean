import CannasHarness.Chapter18ActualCotangentLocalGroupClock
import CannasHarness.Chapter20ActualOpenLegendreOverlap
import Mathlib.Tactic.NormNum

/-! Original §18.1: the same actual cotangent clock on a correctly
recharted base time slice. The covector square is derived, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20ActualOpenLegendreOverlap (Overlap)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem slice_diff_true {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : ℝ × B → B} {U : Set (ℝ × B)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) {t : ℝ} {x : B} (hx : (t,x) ∈ U) :
    HasFDerivAt (fun y : B => F (t,y)) (spatial F (t,x)) x :=
  spatial_hasFDerivAt_slice ((hF _ hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by norm_num))

private theorem actual_inverse_square_of_forward
    {A B : E →L[ℝ] E} {C D : Y →L[ℝ] Y}
    {P Q : E →L[ℝ] Y} {R S : Y →L[ℝ] E}
    (hQ : Q.comp A = C.comp P) (hA : B.comp A = ContinuousLinearMap.id ℝ E)
    (hC : C.comp D = ContinuousLinearMap.id ℝ Y)
    (hP : P.comp R = ContinuousLinearMap.id ℝ Y)
    (hS : S.comp Q = ContinuousLinearMap.id ℝ E) :
    B.comp S = R.comp D := by
  ext w
  let u := R (D w)
  have h₁ := congrArg (fun L : Y →L[ℝ] Y => L (D w)) hP
  change P u = D w at h₁
  have h₂ := congrArg (fun L : E →L[ℝ] Y => L u) hQ
  change Q (A u) = C (P u) at h₂
  have h₃ := congrArg (fun L : Y →L[ℝ] Y => L w) hC
  change C (D w) = w at h₃
  have h₄ := congrArg (fun L : E →L[ℝ] E => L (A u)) hS
  change S (Q (A u)) = A u at h₄
  have h₅ := congrArg (fun L : E →L[ℝ] E => L u) hA
  change B (A u) = u at h₅
  have he : Q (A u) = w := h₂.trans ((congrArg C h₁).trans h₃)
  have hw : S w = A u := (congrArg S he).symm.trans h₄
  change B (S w) = u
  exact (congrArg B hw).trans h₅

/-- Differentiate the given equality of the true local base representatives,
not an equality of the arbitrarily extended functions off the charts. -/
theorem actual_chart_forward_spatial_square (c : Overlap E Y)
    {F : ℝ × E → E} {F' : ℝ × Y → Y}
    {U : Set (ℝ × E)} {U' : Set (ℝ × Y)}
    (hU : IsOpen U) (hU' : IsOpen U') (hF : ContDiffOn ℝ 2 F U)
    (hF' : ContDiffOn ℝ 2 F' U') {t : ℝ} {x : E}
    (hx : x ∈ c.e.source) (hFx : F (t,x) ∈ c.e.source)
    (hm : (t,x) ∈ U) (hm' : (t,c.e x) ∈ U')
    (he : (fun v : E => c.e (F (t,v))) =ᶠ[𝓝 x] fun v => F' (t,c.e v)) :
    (fderiv ℝ (c.e : E → Y) (F (t,x))).comp (spatial F (t,x)) =
      (spatial F' (t,c.e x)).comp (fderiv ℝ (c.e : E → Y) x) := by
  have h₁ := slice_diff_true hU hF hm
  have h₂ := slice_diff_true hU' hF' hm'
  have hxD := ((c.forward_at hx).differentiableAt (by simp)).hasFDerivAt
  have hyD := ((c.forward_at hFx).differentiableAt (by simp)).hasFDerivAt
  have hL := hyD.comp x h₁
  have hR := (h₂.comp x hxD).congr_of_eventuallyEq he
  exact hL.fderiv.symm.trans hR.fderiv

/-- The covector square is the reverse of the differentiated forward
square. Both inverse factors are from the same actual inverse slices. -/
theorem actual_chart_backward_spatial_square (c : Overlap E Y)
    {F G : ℝ × E → E} {X : E → E} {U V : Set (ℝ × E)}
    {F' G' : ℝ × Y → Y} {Ygen : Y → Y} {U' V' : Set (ℝ × Y)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' Ygen U' V')
    {t : ℝ} {x : E} (hx : x ∈ c.e.source) (hFx : F (t,x) ∈ c.e.source)
    (hm : (t,x) ∈ U) (hm' : (t,c.e x) ∈ U')
    (he : (fun v : E => c.e (F (t,v))) =ᶠ[𝓝 x] fun v => F' (t,c.e v)) :
    (spatial G (t,F (t,x))).comp (fderiv ℝ (c.e.symm : Y → E) (c.e (F (t,x)))) =
      (fderiv ℝ (c.e.symm : Y → E) (c.e x)).comp (spatial G' (t,F' (t,c.e x))) := by
  have h₀ := actual_chart_forward_spatial_square c C.open_source C'.open_source
    C.smooth_forward C'.smooth_forward hx hFx hm hm' he
  have hp := c.forward_backward (c.e.map_source hx)
  rw [c.e.left_inv hx] at hp
  exact actual_inverse_square_of_forward h₀ (actual_inverse_left_spatial C hm)
    (actual_inverse_right_spatial C' hm') hp (c.backward_forward hFx)

/-- The precise existing cotangent coordinate transition carries one
true lifted clock point into the other, not just its base projection. -/
theorem actual_cotangent_clock_conjugacy (c : Overlap E Y)
    {F G : ℝ × E → E} {X : E → E} {U V : Set (ℝ × E)}
    {F' G' : ℝ × Y → Y} {Ygen : Y → Y} {U' V' : Set (ℝ × Y)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' Ygen U' V')
    {t : ℝ} {z : Phase E} (hx : z.1 ∈ c.e.source) (hFx : F (t,z.1) ∈ c.e.source)
    (hm : (t,z.1) ∈ U) (hm' : (t,c.e z.1) ∈ U')
    (he : (fun v : E => c.e (F (t,v))) =ᶠ[𝓝 z.1] fun v => F' (t,c.e v)) :
    c.cotangentPartial (liftedCotangentClock F G z t) =
      liftedCotangentClock F' G' (c.cotangentPartial z) t := by
  have h := he.self_of_nhds
  change c.e (F (t,z.1)) = F' (t,c.e z.1) at h
  have hv := actual_chart_backward_spatial_square c C C' hx hFx hm hm' he
  apply Prod.ext h
  change (z.2.comp (spatial G (t,F (t,z.1)))).comp
      (fderiv ℝ (c.e.symm : Y → E) (c.e (F (t,z.1)))) =
    (z.2.comp (fderiv ℝ (c.e.symm : Y → E) (c.e z.1))).comp
      (spatial G' (t,F' (t,c.e z.1)))
  exact congrArg (fun L : Y →L[ℝ] E => z.2.comp L) hv

#print axioms actual_chart_forward_spatial_square
#print axioms actual_chart_backward_spatial_square
#print axioms actual_cotangent_clock_conjugacy
end CannasHarness.Smooth.Ch18ActualCotangentLift
