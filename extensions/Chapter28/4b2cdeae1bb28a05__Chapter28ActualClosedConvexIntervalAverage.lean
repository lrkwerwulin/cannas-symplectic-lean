import CannasHarness.Chapter28RelativeCornerIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28RelativeCornerIntervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => Icc (0:ℝ) 1

def actualRelativeSpatialDerivative (F : E×ℝ→Y) (D : Set E) (p : E×ℝ) : E→L[ℝ]Y :=
  (fderivWithin ℝ F (D×ˢI) p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem actualRelativeSpatialDerivative_smooth (F : E×ℝ→Y) (D : Set E)
    (hD : UniqueDiffOn ℝ D) (hF : ContDiffOn ℝ ∞ F (D×ˢI)) :
    ContDiffOn ℝ ∞ (actualRelativeSpatialDerivative F D) (D×ˢI) := by
  let C := (ContinuousLinearMap.compL ℝ E (E×ℝ) Y).flip (ContinuousLinearMap.inl ℝ E ℝ)
  exact C.contDiff.comp_contDiffOn (hF.fderivWithin (hD.prod uniqueDiffOn_Icc_zero_one) (by simp))

theorem actualRelativeSpatialDerivative_hasFDerivAt (F : E×ℝ→Y) (D : Set E)
    (hF : DifferentiableOn ℝ F (D×ˢI)) (x : E) (hx : x∈interior D) (t : ℝ) (ht : t∈I) :
    HasFDerivAt (fun y↦F (y,t)) (actualRelativeSpatialDerivative F D (x,t)) x := by
  have hj : HasFDerivAt (fun y : E↦(y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv (by
      ext v <;> rfl)
  have hM : MapsTo (fun y : E↦(y,t)) (interior D) (D×ˢI) :=
    fun _ hy↦⟨interior_subset hy,ht⟩
  exact (((hF (x,t) ⟨interior_subset hx,ht⟩).hasFDerivWithinAt.comp x
    hj.hasFDerivWithinAt hM).hasFDerivAt (isOpen_interior.mem_nhds hx))

/-- Differentiation of the literal integral over a closed interval,
including on the closed convex spatial boundary. No extension of
the integrand outside the given product is required. -/
theorem actualClosedConvexAverage_hasFDerivWithinAt
    (D : Set E) (hClosed : IsClosed D) (hCv : Convex ℝ D) (hInt : (interior D).Nonempty)
    (F : E×ℝ→Y) (hF : ContDiffOn ℝ ∞ F (D×ˢI)) (x : E) (hx : x∈D) :
    HasFDerivWithinAt (fun y↦∫t : ℝ in 0..1,F (y,t))
      (∫t : ℝ in 0..1,actualRelativeSpatialDerivative F D (x,t)) D x := by
  let S := interior D
  let G : E→Y := fun y↦∫t : ℝ in 0..1,F (y,t)
  let Q := actualRelativeSpatialDerivative F D
  let L : E→E→L[ℝ]Y := fun y↦∫t : ℝ in 0..1,Q (y,t)
  have hUD := uniqueDiffOn_convex hCv hInt
  have hQ := actualRelativeSpatialDerivative_smooth F D hUD hF
  have hSub : S×ˢI⊆D×ˢI := fun _ h↦⟨interior_subset h.1,h.2⟩
  have hG : ContinuousOn G D := relativeUnitAverage_continuousOn F D hF.continuousOn
  have hL : ContinuousOn L D := relativeUnitAverage_continuousOn Q D hQ.continuousOn
  have hS (y : E) (hy : y∈S) : HasFDerivAt G (L y) y :=
    relativeUnitAverage_hasFDerivAt_open F Q S isOpen_interior y hy
      (hF.continuousOn.mono hSub) (hQ.continuousOn.mono hSub)
      (actualRelativeSpatialDerivative_hasFDerivAt F D (hF.differentiableOn (by simp)))
  have hSD : closure S=D := by
    rw [hCv.closure_interior_eq_closure_of_nonempty_interior hInt,hClosed.closure_eq]
  have hDiff : DifferentiableOn ℝ G S := fun y hy↦(hS y hy).differentiableAt.differentiableWithinAt
  have hCont (y : E) (hy : y∈closure S) : ContinuousWithinAt G S y :=
    (hG y (hSD ▸ hy)).mono interior_subset
  have hEq : (fun y↦fderiv ℝ G y)=ᶠ[𝓝[S] x] L := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hS y hy).fderiv
  have hLim : Tendsto (fun y↦fderiv ℝ G y) (𝓝[S] x) (𝓝 (L x)) :=
    ((hL x hx).mono interior_subset).congr' hEq.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff hCv.interior isOpen_interior hCont hLim
  rw [hSD] at h
  exact h

/-- All finite orders by differentiation within the same closed
product; the induction uses the actual spatial-jet field itself. -/
theorem actualClosedConvexAverage_contDiffOn_nat (D : Set E) (hClosed : IsClosed D)
    (hCv : Convex ℝ D) (hInt : (interior D).Nonempty) (n : ℕ) :
    ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : E×ℝ→Y),ContDiffOn ℝ ∞ F (D×ˢI)→
      ContDiffOn ℝ n (fun x↦∫t : ℝ in 0..1,F (x,t)) D := by
  induction n with
  | zero =>
    intro Y _ _ F hF
    exact contDiffOn_zero.mpr (relativeUnitAverage_continuousOn F D hF.continuousOn)
  | succ n ih =>
    intro Y _ _ F hF
    have hD := uniqueDiffOn_convex hCv hInt
    have hQ := actualRelativeSpatialDerivative_smooth F D hD hF
    have hN := ih (E→L[ℝ]Y) (actualRelativeSpatialDerivative F D) hQ
    change ContDiffOn ℝ ((n:ℕ∞ω)+1) (fun x↦∫t : ℝ in 0..1,F (x,t)) D
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hD).mpr
      ⟨by simp,_,hN,actualClosedConvexAverage_hasFDerivWithinAt D hClosed hCv hInt F hF⟩

theorem actualClosedConvexAverage_contDiffOn (D : Set E) (hClosed : IsClosed D)
    (hCv : Convex ℝ D) (hInt : (interior D).Nonempty) (F : E×ℝ→Y)
    (hF : ContDiffOn ℝ ∞ F (D×ˢI)) :
    ContDiffOn ℝ ∞ (fun x↦∫t : ℝ in 0..1,F (x,t)) D :=
  contDiffOn_infty.mpr fun n↦actualClosedConvexAverage_contDiffOn_nat D hClosed hCv hInt n Y F hF
end CannasHarness.Chapter28ActualClosedConvexIntervalAverage
