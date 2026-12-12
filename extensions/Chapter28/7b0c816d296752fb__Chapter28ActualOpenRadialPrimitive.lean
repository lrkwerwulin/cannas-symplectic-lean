import CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualOpenRadialPrimitive
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "I" => Icc (0:ℝ) 1

/-- The literal radial primitive vanishes at its center, with no
closedness hypothesis or regular-stratum restriction. -/
theorem actualConvexRadialOneForm_center (B : E→A₂) (c : E) :
    actualConvexRadialOneForm B c c=0 := by
  unfold actualConvexRadialOneForm actualConvexRadialTwoFormIntegrand
  simp only [sub_self,_root_.map_zero,smul_zero,intervalIntegral.integral_zero]

/-- At a vanishing center of the actual original form, the entire
first derivative of the primitive vanishes, not only its alternation. -/
theorem actualConvexRadialOneForm_hasFDerivAt_center_zero
    (D : Set E) (hCl : IsClosed D) (hCv : Convex ℝ D)
    (B : E→A₂) (hB : ContDiffOn ℝ ∞ B D) (c : E)
    (hc : c∈interior D) (hBc : B c=0) :
    HasFDerivAt (actualConvexRadialOneForm B c) (0 : E→L[ℝ]A₁) c := by
  have hInt : (interior D).Nonempty := ⟨c,hc⟩
  have hcD : c∈D := interior_subset hc
  let F := actualConvexRadialTwoFormIntegrand B c
  let Q : ℝ→E→L[ℝ]A₁ := fun t↦actualRelativeSpatialDerivative F D (c,t)
  have hQ (t : ℝ) (ht : t∈I) : Q t=0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w=![w 0] := by funext i; fin_cases i; rfl
    rw [hw]
    change actualRelativeSpatialDerivative (actualConvexRadialTwoFormIntegrand B c) D (c,t)
      u ![w 0]=0
    rw [actualConvexRadialSpatial_eval D hCv (uniqueDiffOn_convex hCv hInt) B hB c c hcD hcD t ht]
    have hp : actualConvexRadialPoint c (c,t)=c := by simp [actualConvexRadialPoint]
    rw [hp,hBc,sub_self]
    have hz : fderivWithin ℝ B D c u ![0,w 0]=0 := by
      change (curryLeft (fderivWithin ℝ B D c u) (0:E)) ![w 0]=0
      simp
    rw [hz]
    simp
  have hI : (∫t : ℝ in 0..1,Q t)=0 := by
    have h := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1) (f:=Q) (g:=fun _ : ℝ↦(0:E→L[ℝ]A₁))
      (fun t ht↦hQ t (by simpa only [uIcc_of_le zero_le_one] using ht))
    rwa [intervalIntegral.integral_zero] at h
  have hW : HasFDerivWithinAt (actualConvexRadialOneForm B c) (∫t : ℝ in 0..1,Q t) D c :=
    actualClosedConvexAverage_hasFDerivWithinAt D hCl hCv hInt F
      (actualConvexRadialTwoFormIntegrand_smooth D hCv B hB c hcD) c hcD
  rw [hI] at hW
  exact hW.hasFDerivAt (mem_interior_iff_mem_nhds.mp hc)

/-- Use any genuine closed convex neighborhood inside a true smooth
open domain. Endpoints are handled with unique relative derivatives;
on the interior the conclusion is the ordinary exterior derivative. -/
theorem actualOpenRadialPrimitive_onConvexNeighborhood
    (U D : Set E) (hU : IsOpen U) (hCl : IsClosed D) (hCv : Convex ℝ D)
    (hDU : D⊆U) (B : E→A₂) (hB : ContDiffOn ℝ ∞ B U)
    (hClosed : ∀y∈U,extDeriv B y=0) (c : E) (hc : c∈interior D) (hBc : B c=0) :
    let b := actualConvexRadialOneForm B c
    ContDiffOn ℝ ∞ b (interior D) ∧ b c=0 ∧
      HasFDerivAt b (0:E→L[ℝ]A₁) c ∧ ∀y∈interior D,extDeriv b y=B y := by
  dsimp only
  have hInt : (interior D).Nonempty := ⟨c,hc⟩
  have hD := uniqueDiffOn_convex hCv hInt
  have hBD := hB.mono hDU
  have hcD : c∈D := interior_subset hc
  have hCD (y : E) (hy : y∈D) : extDerivWithin B D y=0 := by
    have hd := ((hB y (hDU hy)).contDiffAt (hU.mem_nhds (hDU hy))).differentiableAt (by simp)
    change alternatizeUncurryFin (fderivWithin ℝ B D y)=0
    rw [hd.fderivWithin (hD y hy)]
    exact hClosed y (hDU hy)
  refine ⟨(actualConvexRadialOneForm_smooth D hCl hCv hInt B hBD c hcD).mono interior_subset,
    actualConvexRadialOneForm_center B c,
    actualConvexRadialOneForm_hasFDerivAt_center_zero D hCl hCv B hBD c hc hBc,?_⟩
  intro y hy
  have h := actualConvexRadialOneForm_extDerivWithin D hCl hCv hInt B hBD hCD c y hcD (interior_subset hy)
  change alternatizeUncurryFin (fderivWithin ℝ (actualConvexRadialOneForm B c) D y)=B y at h
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)] at h
  exact h

/-- A literal positive-radius convex neighborhood is obtained from
openness, retaining the actual original real interval integral. -/
theorem exists_actualOpenRadialPrimitive
    (U : Set E) (hU : IsOpen U) (B : E→A₂) (hB : ContDiffOn ℝ ∞ B U)
    (hClosed : ∀y∈U,extDeriv B y=0) (c : E) (hc : c∈U) (hBc : B c=0) :
    ∃r>0, Metric.closedBall c r⊆U ∧
    let b := actualConvexRadialOneForm B c
    ContDiffOn ℝ ∞ b (Metric.ball c r) ∧ b c=0 ∧
      HasFDerivAt b (0:E→L[ℝ]A₁) c ∧ ∀y∈Metric.ball c r,extDeriv b y=B y := by
  obtain ⟨e,he,hE⟩ := Metric.isOpen_iff.mp hU c hc
  let r : ℝ := e/2
  have hr : 0<r := half_pos he
  have hsub : Metric.closedBall c r⊆U :=
    (Metric.closedBall_subset_ball (half_lt_self he)).trans hE
  have h' := Metric.ball_subset_interior_closedBall
    (x:=c) (ε:=r)
  have h := actualOpenRadialPrimitive_onConvexNeighborhood U (Metric.closedBall c r)
    hU Metric.isClosed_closedBall (convex_closedBall c r) hsub B hB hClosed c (h' (Metric.mem_ball_self hr)) hBc
  exact ⟨r,hr,hsub,h.1.mono h',h.2.1,h.2.2.1,fun y hy↦h.2.2.2 y (h' hy)⟩

end CannasHarness.Chapter28ActualOpenRadialPrimitive
