import CannasHarness.Chapter30ActualBookAngleClockParameters

/-! The genuine coordinate rectangles, including singleton
angle slices, have exactly the asserted image in the same
actual base/angle/clock parameters. This gives a common exact
atlas bridge for the physical cut and for attaching it back. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))

/-- Exact native image of every restricted coordinate rectangle,
including arbitrary nonopen base sets and single-angle slices.
No measure or missing section is supplied as a premise. -/
theorem actual_book_angle_clock_parameter_rectangle_image
    (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c)
    (A : Set E) (W T : Set ℝ)
    (hA : A⊆bookActualPrincipalBaseDomain (n:=n) U b)
    (hW : W⊆Ioo 0 1) (hT : T⊆Ioo (-c) c) :
    let X := (U×actualBookOpenTurn)×nativeMomentInterval c
    let p := actualBookAngleClockParameters (n:=n) U hU b c hc
    let l := bookAmbientAngleClockCoordinates n
    p '' (l ⁻¹' ((A×ˢW)×ˢT)) =
      {q : X | (q.1.1:B)∈(chartAt E b).symm '' A ∧ (q.1.2:ℝ)∈W ∧ (q.2:ℝ)∈T} := by
  let C := chartAt E b
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let l := bookAmbientAngleClockCoordinates n
  let X := (U×actualBookOpenTurn)×nativeMomentInterval c
  let R : Set V := l ⁻¹' ((A×ˢW)×ˢT)
  let Q : Set X := {q : X | (q.1.1:B)∈C.symm '' A ∧ (q.1.2:ℝ)∈W ∧ (q.2:ℝ)∈T}
  have hs : p.source=l ⁻¹' ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) :=
    actual_book_angle_clock_parameter_source (n:=n) U hU b c hc
  have hR : R⊆p.source := by
    rw [hs]
    intro x hx
    exact ⟨⟨hA hx.1.1,hW hx.1.2⟩,hT hx.2⟩
  change p '' R=Q
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x (hR hx)
    change ((p x).1.1:B)=C.symm (l x).1.1 ∧
      ((p x).1.2:ℝ)=(l x).1.2 ∧ ((p x).2:ℝ)=(l x).2 at h
    refine ⟨⟨(l x).1.1,hx.1.1,h.1.symm⟩,?_,?_⟩
    · rw [h.2.1]
      exact hx.1.2
    · rw [h.2.2]
      exact hx.2
  · rintro ⟨⟨y,hy,hEq⟩,hAngle,hClock⟩
    change C.symm y=(q.1.1:B) at hEq
    let yz : (E×ℝ)×ℝ := ((y,(q.1.2:ℝ)),(q.2:ℝ))
    let x : V := l.symm yz
    have hX : l x=yz := l.apply_symm_apply yz
    have hx : x∈R := by
      change l x∈((A×ˢW)×ˢT)
      rw [hX]
      exact ⟨⟨hy,hAngle⟩,hClock⟩
    have h := actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x (hR hx)
    change ((p x).1.1:B)=C.symm (l x).1.1 ∧
      ((p x).1.2:ℝ)=(l x).1.2 ∧ ((p x).2:ℝ)=(l x).2 at h
    rw [hX] at h
    refine ⟨x,hx,?_⟩
    exact Prod.ext (Prod.ext (Subtype.ext (h.1.trans hEq)) (Subtype.ext h.2.1)) (Subtype.ext h.2.2)

#print axioms actual_book_angle_clock_parameter_rectangle_image
end CannasHarness.Smooth.Ch30BookCircle
