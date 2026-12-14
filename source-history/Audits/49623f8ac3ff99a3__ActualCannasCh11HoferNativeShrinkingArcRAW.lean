import CannasHarness.Chapter11HoferActualNativeShrinkingArc

/-! Literal independent statement checks with the same signed
Riemann integral of the actual contact action density. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Filter
open scoped Topology
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.Ch11HoferActualSeparatedMarks
open CannasHarness.Smooth.Ch11HoferActualAngularAction

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem auditActualHoferUniformSignedContactIntegralLengthBound
    (F : ActualHoferUniformAngularFamily ι E) (i : ι) (a b : ℝ) :
    |markedEndpointIntegral (fun t => F.α i
      (F.f i (actualHoferReparametrizedBoundaryPoint (F.ρ i) (F.u i) (F.η i) t))
      (deriv (F.f i ∘ actualHoferReparametrizedBoundaryPoint (F.ρ i) (F.u i) (F.η i)) t)) a b| ≤
      (2*F.A*F.G/min (F.κ/4) (F.κ*F.r/16)) * |b-a| :=
  actual_hofer_uniform_angular_action_length_bound F i a b

theorem auditActualHoferUniformSignedContactIntegralShrinks
    (F : ActualHoferUniformAngularFamily ι E) {l : Filter ι} (a b : ι → ℝ)
    (hLength : Tendsto (fun i => |b i-a i|) l (𝓝 0)) :
    Tendsto (fun i => markedEndpointIntegral (actualHoferReparametrizedContactDensity
      (F.f i) (F.α i) (F.ρ i) (F.u i) (F.η i)) (a i) (b i)) l (𝓝 0) :=
  actual_hofer_uniform_angular_action_tends_zero_on_shrinking_intervals F a b hLength

#print axioms auditActualHoferUniformSignedContactIntegralLengthBound
#print axioms auditActualHoferUniformSignedContactIntegralShrinks
