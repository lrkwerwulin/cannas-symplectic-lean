import CannasHarness.Chapter28ActualConvexRadialTwoFormData

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "Iₜ" => Icc (0:ℝ) 1

/-- An actual alternating one-form evaluated as a continuous linear covector. -/
def actualRadialOneFormCovector : A₁→L[ℝ](E→L[ℝ]ℝ) :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem actualRadialOneFormCovector_apply (a:A₁) (v:E) :
    actualRadialOneFormCovector a v=a ![v] := by
  let C := ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  have h := congrArg (fun b:A₁↦b ![v]) (C.apply_symm_apply a)
  exact h

/-- Literal straight-line integrand in degree one: unlike the
 degree-two integrand, there is no extra power of time. -/
def actualClosedConvexPotentialIntegrand (α:E→A₁) (c:E) (q:E×ℝ) : ℝ :=
  actualRadialOneFormCovector (α (actualConvexRadialPoint c q)) (q.1-c)

/-- Normalized genuine scalar radial potential, not a specified primitive. -/
def actualClosedConvexRadialPotential (α:E→A₁) (c x:E) : ℝ :=
  ∫t : ℝ in 0..1,actualClosedConvexPotentialIntegrand α c (x,t)

theorem actualClosedConvexRadialPotential_center (α:E→A₁) (c:E) :
    actualClosedConvexRadialPotential α c c=0 := by
  simp only [actualClosedConvexRadialPotential,actualClosedConvexPotentialIntegrand,sub_self,_root_.map_zero,
    intervalIntegral.integral_zero]

theorem actualClosedConvexPotentialIntegrand_smooth
    (D:Set E) (hCv:Convex ℝ D) (α:E→A₁) (hα:ContDiffOn ℝ ∞ α D) (c:E) (hc:c∈D) :
    ContDiffOn ℝ ∞ (actualClosedConvexPotentialIntegrand α c) (D×ˢIₜ) := by
  have hM : MapsTo (actualConvexRadialPoint c) (D×ˢIₜ) D := fun q hq↦
    actualConvexRadialPoint_mem D hCv c q.1 hc hq.1 q.2 hq.2
  have hRad := hα.comp (actualConvexRadialPoint_contDiff c).contDiffOn hM
  have hR := (actualRadialOneFormCovector (E:=E)).contDiff.comp_contDiffOn hRad
  have hX : ContDiff ℝ ∞ (fun q:E×ℝ↦q.1-c) := contDiff_fst.sub contDiff_const
  exact hR.clm_apply hX.contDiffOn

theorem actualClosedConvexRadialPotential_smooth
    (D:Set E) (hCl:IsClosed D) (hCv:Convex ℝ D) (hInt:(interior D).Nonempty)
    (α:E→A₁) (hα:ContDiffOn ℝ ∞ α D) (c:E) (hc:c∈D) :
    ContDiffOn ℝ ∞ (actualClosedConvexRadialPotential α c) D :=
  actualClosedConvexAverage_contDiffOn D hCl hCv hInt _
    (actualClosedConvexPotentialIntegrand_smooth D hCv α hα c hc)

/-- Compute the actual spatial jet of the scalar integrand within
D, also for boundary points in both factors. -/
theorem actualClosedConvexPotential_spatialDerivative
    (D:Set E) (hCv:Convex ℝ D) (hD:UniqueDiffOn ℝ D) (α:E→A₁) (hα:ContDiffOn ℝ ∞ α D)
    (c x:E) (hc:c∈D) (hx:x∈D) (t:ℝ) (ht:t∈Iₜ) (v:E) :
    let z := actualConvexRadialPoint c (x,t)
    actualRelativeSpatialDerivative (actualClosedConvexPotentialIntegrand α c) D (x,t) v=
      t*actualRadialOneFormCovector (fderivWithin ℝ α D z v) (x-c)+actualRadialOneFormCovector (α z) v := by
  intro z
  let F := actualClosedConvexPotentialIntegrand α c
  let A := actualRadialOneFormCovector (E:=E)
  have hz : z∈D := actualConvexRadialPoint_mem D hCv c x hc hx t ht
  have hF := actualClosedConvexPotentialIntegrand_smooth D hCv α hα c hc
  have hp : HasFDerivAt (fun y:E↦(y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv (by ext w <;> rfl)
  have hMap₁ : MapsTo (fun y:E↦(y,t)) D (D×ˢIₜ) := fun _ hy↦⟨hy,ht⟩
  have hj := ((hF.differentiableOn (by simp)) (x,t) ⟨hx,ht⟩).hasFDerivWithinAt.comp x
    hp.hasFDerivWithinAt hMap₁
  have hJ : HasFDerivWithinAt (fun y↦F (y,t)) (actualRelativeSpatialDerivative F D (x,t)) D x := hj
  have hMap₂ : MapsTo (fun y↦actualConvexRadialPoint c (y,t)) D D := fun y hy↦
    actualConvexRadialPoint_mem D hCv c y hc hy t ht
  have hR := (((hα.differentiableOn (by simp)) z hz).hasFDerivWithinAt.comp x
    (actualConvexRadialPoint_hasFDerivAt_x c x t).hasFDerivWithinAt hMap₂)
  have hA : HasFDerivAt (A:A₁→E→L[ℝ]ℝ) A (α z) := A.hasFDerivAt
  have hc' := hA.comp_hasFDerivWithinAt x hR
  have hx' := (((ContinuousLinearMap.id ℝ E).hasFDerivAt (x:=x)).sub_const c).hasFDerivWithinAt (s:=D)
  have hFull := hc'.clm_apply hx'
  have he := congrArg (fun L:E→L[ℝ]ℝ↦L v)
    ((hJ.fderivWithin (hD x hx)).symm.trans (hFull.fderivWithin (hD x hx)))
  simp [smul_eq_mul] at he
  change actualRelativeSpatialDerivative F D (x,t) v=_
  rw [_root_.map_sub]
  exact he.trans (add_comm _ _)

/-- Exterior closure turns the derivative of the spatial integrand
into the derivative in time of t times the moving covector. -/
theorem actualClosedConvexPotential_timeFTC
    (D:Set E) (hCv:Convex ℝ D) (hD:UniqueDiffOn ℝ D) (α:E→A₁) (hα:ContDiffOn ℝ ∞ α D)
    (hClosed:∀y∈D,extDerivWithin α D y=0)
    (c x:E) (hc:c∈D) (hx:x∈D) (t:ℝ) (ht:t∈Iₜ) (v:E) :
    HasDerivWithinAt (fun s↦s*α (actualConvexRadialPoint c (x,s)) ![v])
      (actualRelativeSpatialDerivative (actualClosedConvexPotentialIntegrand α c) D (x,t) v) Iₜ t := by
  let z := actualConvexRadialPoint c (x,t)
  have hz : z∈D := actualConvexRadialPoint_mem D hCv c x hc hx t ht
  have hM : MapsTo (fun s↦actualConvexRadialPoint c (x,s)) Iₜ D := fun s hs↦
    actualConvexRadialPoint_mem D hCv c x hc hx s hs
  have hR := (((hα.differentiableOn (by simp)) z hz).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (actualConvexRadialPoint_hasDerivAt_t c x t).hasDerivWithinAt hM)
  have hEval := (actualRadialAltEval ![v]).hasFDerivAt.comp_hasDerivWithinAt t hR
  have h := ((hasDerivAt_id t).hasDerivWithinAt (s:=Iₜ)).mul hEval
  apply h.congr_deriv
  have hs := congrArg (fun q : E [⋀^Fin 2]→L[ℝ]ℝ ↦q ![x-c,v]) (hClosed z hz)
  rw [show extDerivWithin α D z=alternatizeUncurryFin (fderivWithin ℝ α D z) from rfl,
    actualRadialAlternatize_one_eval] at hs
  have hSym : fderivWithin ℝ α D z (x-c) ![v]=fderivWithin ℝ α D z v ![x-c] := sub_eq_zero.mp hs
  rw [actualClosedConvexPotential_spatialDerivative D hCv hD α hα c x hc hx t ht v]
  change 1*α z ![v]+t*fderivWithin ℝ α D z (x-c) ![v]=_
  rw [one_mul,hSym,actualRadialOneFormCovector_apply,actualRadialOneFormCovector_apply,add_comm]

/-- The actual scalar primitive on a closed full-dimensional convex
D has exactly the original within derivative on all of D. The proof
uses no smooth extension past the boundary and no supplied potential. -/
theorem actualClosedConvexRadialPotential_hasFDerivWithinAt
    (D:Set E) (hCl:IsClosed D) (hCv:Convex ℝ D) (hInt:(interior D).Nonempty)
    (α:E→A₁) (hα:ContDiffOn ℝ ∞ α D) (hClosed:∀y∈D,extDerivWithin α D y=0)
    (c x:E) (hc:c∈D) (hx:x∈D) :
    HasFDerivWithinAt (actualClosedConvexRadialPotential α c)
      (actualRadialOneFormCovector (α x)) D x := by
  let F := actualClosedConvexPotentialIntegrand α c
  let Q := fun t:ℝ↦actualRelativeSpatialDerivative F D (x,t)
  have hD := uniqueDiffOn_convex hCv hInt
  have hF := actualClosedConvexPotentialIntegrand_smooth D hCv α hα c hc
  have hDiff := actualClosedConvexAverage_hasFDerivWithinAt D hCl hCv hInt F hF x hx
  have hDiff' : HasFDerivWithinAt (actualClosedConvexRadialPotential α c) (∫t : ℝ in 0..1,Q t) D x := hDiff
  have hQ : ContinuousOn Q Iₜ := (actualRelativeSpatialDerivative_smooth F D hD hF).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht↦⟨hx,ht⟩)
  have hQI : IntervalIntegrable Q volume 0 1 := hQ.intervalIntegrable_of_Icc zero_le_one
  apply hDiff'.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.intervalIntegral_apply hQI v]
  have hL : ContinuousOn (fun t↦Q t v) Iₜ := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hQ
  let f := fun t:ℝ↦t*α (actualConvexRadialPoint c (x,t)) ![v]
  have hH : ContinuousOn f Iₜ := by
    have hM : MapsTo (fun t↦actualConvexRadialPoint c (x,t)) Iₜ D := fun t ht↦
      actualConvexRadialPoint_mem D hCv c x hc hx t ht
    have hR := hα.continuousOn.comp ((actualConvexRadialPoint_contDiff c).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn hM
    exact continuousOn_id.mul ((actualRadialAltEval ![v]).continuous.comp_continuousOn hR)
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH
    (fun t ht↦((actualClosedConvexPotential_timeFTC D hCv hD α hα hClosed c x hc hx t
      (Ioo_subset_Icc_self ht) v).mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
    (hL.intervalIntegrable_of_Icc zero_le_one)
  rw [hFtc]
  simp [f,actualConvexRadialPoint]

#print axioms actualClosedConvexRadialPotential_center
#print axioms actualClosedConvexRadialPotential_smooth
#print axioms actualClosedConvexPotential_spatialDerivative
#print axioms actualClosedConvexPotential_timeFTC
#print axioms actualClosedConvexRadialPotential_hasFDerivWithinAt
end CannasHarness.Chapter28ActualClosedConvexRadialPotential
