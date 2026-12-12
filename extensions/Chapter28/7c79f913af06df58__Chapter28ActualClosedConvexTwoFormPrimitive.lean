import CannasHarness.Chapter28ActualConvexRadialTwoFormData
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval BigOperators
namespace CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "I" => Icc (0:ℝ) 1

/-- The actual exterior-closedness equation transforms the two
spatial derivatives of the straight-line integrand into a time
derivative on the unchanged relative time interval. -/
theorem actualConvexRadialTwoForm_timeFTC (D : Set E) (hCv : Convex ℝ D) (hD : UniqueDiffOn ℝ D)
    (β : E→A₂) (hβ : ContDiffOn ℝ ∞ β D) (hClosed : ∀ y∈D,extDerivWithin β D y=0)
    (c x : E) (hc : c∈D) (hx : x∈D) (u v : E) (t : ℝ) (ht : t∈I) :
    let Q := actualRelativeSpatialDerivative (actualConvexRadialTwoFormIntegrand β c) D
    HasDerivWithinAt (fun s↦s^2 * β (actualConvexRadialPoint c (x,s)) ![u,v])
      (Q (x,t) u ![v]-Q (x,t) v ![u]) I t := by
  dsimp only
  let y := actualConvexRadialPoint c (x,t)
  have hy : y∈D := actualConvexRadialPoint_mem D hCv c x hc hx t ht
  have hM : MapsTo (fun s↦actualConvexRadialPoint c (x,s)) I D :=
    fun s hs↦actualConvexRadialPoint_mem D hCv c x hc hx s hs
  have hB := ((hβ y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (actualConvexRadialPoint_hasDerivAt_t c x t).hasDerivWithinAt hM
  have hV := (actualRadialAltEval ![u,v]).hasFDerivAt.comp_hasDerivWithinAt t hB
  have h := (((hasDerivAt_id t).pow 2).hasDerivWithinAt (s:=I)).mul hV
  apply h.congr_deriv
  change 2*t^(2-1)*1*β y ![u,v]+t^2*fderivWithin ℝ β D y (x-c) ![u,v]=_
  have hz := congrArg (fun B : E [⋀^Fin 3]→L[ℝ]ℝ↦B ![x-c,u,v]) (hClosed y hy)
  rw [show extDerivWithin β D y=alternatizeUncurryFin (fderivWithin ℝ β D y) from rfl,
    actualRadialAlternatize_two_eval] at hz
  change fderivWithin ℝ β D y (x-c) ![u,v]-fderivWithin ℝ β D y u ![x-c,v]+
    fderivWithin ℝ β D y v ![x-c,u]=0 at hz
  rw [actualConvexRadialSpatial_eval D hCv hD β hβ c x hc hx t ht u v,
    actualConvexRadialSpatial_eval D hCv hD β hβ c x hc hx t ht v u]
  change _=t*(t*fderivWithin ℝ β D y u ![x-c,v]+β y ![u,v])-
    t*(t*fderivWithin ℝ β D y v ![x-c,u]+β y ![v,u])
  rw [actualRadialTwoForm_swap (β y) u v]
  norm_num only [Nat.reduceSub,pow_one,mul_one]
  linear_combination (t^2)*hz

/-- Native Poincaré identity for the literal radial integral on a
closed convex full-dimensional set. It holds at all points of D,
not merely on the open regular stratum. -/
theorem actualConvexRadialOneForm_extDerivWithin
    (D : Set E) (hClosedD : IsClosed D) (hCv : Convex ℝ D) (hInt : (interior D).Nonempty)
    (β : E→A₂) (hβ : ContDiffOn ℝ ∞ β D) (hClosed : ∀ y∈D,extDerivWithin β D y=0)
    (c x : E) (hc : c∈D) (hx : x∈D) :
    extDerivWithin (actualConvexRadialOneForm β c) D x=β x := by
  let F := actualConvexRadialTwoFormIntegrand β c
  let Q := fun t : ℝ↦actualRelativeSpatialDerivative F D (x,t)
  have hD := uniqueDiffOn_convex hCv hInt
  have hF := actualConvexRadialTwoFormIntegrand_smooth D hCv β hβ c hc
  have hDiff := actualClosedConvexAverage_hasFDerivWithinAt D hClosedD hCv hInt F hF x hx
  rw [show extDerivWithin (actualConvexRadialOneForm β c) D x =
      alternatizeUncurryFin (fderivWithin ℝ (actualConvexRadialOneForm β c) D x) from rfl]
  have hDiff' : HasFDerivWithinAt (actualConvexRadialOneForm β c) (∫t : ℝ in 0..1,Q t) D x := hDiff
  rw [hDiff'.fderivWithin (hD x hx)]
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1] : Fin 2→E)=w := by
    funext i
    fin_cases i <;> rfl
  let u := w 0
  let v := w 1
  change (![u,v] : Fin 2→E)=w at hw
  rw [←hw,actualRadialAlternatize_one_eval]
  have hQ : ContinuousOn Q I := (actualRelativeSpatialDerivative_smooth F D hD hF).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht↦⟨hx,ht⟩)
  have hQI : IntervalIntegrable Q volume 0 1 := hQ.intervalIntegrable_of_Icc zero_le_one
  have hL (z : E) : ContinuousOn (fun t↦Q t z) I :=
    (ContinuousLinearMap.apply ℝ A₁ z).continuous.comp_continuousOn hQ
  have hP (z w : E) : ContinuousOn (fun t↦Q t z ![w]) I :=
    (actualRadialAltEval ![w]).continuous.comp_continuousOn (hL z)
  have hPair (z w : E) :
      ((∫t : ℝ in 0..1,Q t) z) ![w]=∫t : ℝ in 0..1,Q t z ![w] := by
    rw [ContinuousLinearMap.intervalIntegral_apply hQI z]
    exact ((actualRadialAltEval ![w]).intervalIntegral_comp_comm
      ((hL z).intervalIntegrable_of_Icc zero_le_one)).symm
  rw [hPair u v,hPair v u,←intervalIntegral.integral_sub
    ((hP u v).intervalIntegrable_of_Icc zero_le_one) ((hP v u).intervalIntegrable_of_Icc zero_le_one)]
  let H := fun s : ℝ↦s^2*β (actualConvexRadialPoint c (x,s)) ![u,v]
  have hH : ContinuousOn H I := by
    have hM : MapsTo (fun s↦actualConvexRadialPoint c (x,s)) I D :=
      fun s hs↦actualConvexRadialPoint_mem D hCv c x hc hx s hs
    have hR := hβ.continuousOn.comp
      ((actualConvexRadialPoint_contDiff c).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hM
    exact (continuous_id.pow 2).continuousOn.mul ((actualRadialAltEval ![u,v]).continuous.comp_continuousOn hR)
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH
    (fun t ht↦((actualConvexRadialTwoForm_timeFTC D hCv hD β hβ hClosed c x hc hx u v t
      (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
    (((hP u v).sub (hP v u)).intervalIntegrable_of_Icc zero_le_one)
  rw [hFtc]
  simp [H,actualConvexRadialPoint]
end CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
