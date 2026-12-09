import CannasHarness.Chapter04LocalEndpointVariation
import CannasHarness.Chapter04SignedDistance
import CannasHarness.Chapter04SmoothDistance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The actual squared-distance envelope in one chart

Cannas da Silva HW4 item 3, p. 27–28 / PDF35:b007, PDF36:b001–b005.
A single constant-speed distance-realizing path provides competing
trial energies as either endpoint varies. Their first derivative
equals that of the actual squared distance when the latter is
differentiable there. No varying family of minimizing geodesics,
smooth exponential map, or cut-locus theorem is assumed. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
open CannasHarness.CannasSix.Ch19
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04SpeedVariance
open CannasHarness.Smooth.Ch04HW2
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04LocalEndpointVariation
open CannasHarness.Smooth.Ch04SignedDistance
open CannasHarness.Smooth.Ch04SmoothDistance

namespace CannasHarness.Smooth.Ch04DistanceEnvelope

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "J" => Icc (0 : ℝ) 1

/-- The true book distance squared is bounded by the action of every
smooth unit-interval competitor, whether regular or not. -/
theorem squaredDistance_le_actualAction (g : SmoothRiemannianMetric E M)
    (gamma : ℝ → M) (hs : ContMDiffOn IReal IBase ∞ gamma J) :
    riemannianDistance g (gamma 0) (gamma 1) ^ 2 ≤ intervalAction g.metric gamma 0 1 := by
  have hd : 0 ≤ riemannianDistance g (gamma 0) (gamma 1) := by
    rw [riemannianDistance_eq_smoothInf]
    apply le_csInf
    · exact ⟨riemannianLength g gamma,gamma,rfl,rfl,hs,rfl⟩
    · rintro r ⟨delta,_,_,_,hl⟩
      rw [hl,← intervalArcLength_unit]
      exact intervalArcLength_nonneg g.metric delta zero_le_one
  have hSpeed : ContinuousOn (intervalSpeed g.metric gamma 0 1) J :=
    intervalSpeed_continuous_of_square g.metric gamma
      (intervalSpeedSquared_smooth g gamma zero_lt_one hs).continuousOn
  have hsquare := squaredIntegral_le_energy
    (intervalSpeed g.metric gamma 0 1) zero_lt_one hSpeed
  change intervalArcLength g.metric gamma 0 1 ^ 2 / ((1 : ℝ) - 0) ≤
    intervalAction g.metric gamma 0 1 at hsquare
  rw [sub_zero,div_one,intervalArcLength_unit] at hsquare
  exact (pow_le_pow_left₀ hd (riemannianDistance_le_smoothLength g gamma hs) 2).trans hsquare

private theorem equal_deriv_of_touching_below {D A : ℝ → ℝ} {d a : ℝ}
    (hD : HasDerivAt D d 0) (hA : HasDerivAt A a 0)
    (hValue : D 0 = A 0) (hLe : ∀ᶠ s : ℝ in 𝓝 0, A s ≤ D s) : d = a := by
  have hMin : IsLocalMin (fun s : ℝ ↦ D s - A s) 0 :=
    hLe.mono fun s hs ↦ by
      change D 0 - A 0 ≤ D s - A s
      rw [hValue,sub_self]
      exact sub_nonneg.mpr hs
  exact sub_eq_zero.mp (hMin.hasDerivAt_eq_zero (hD.sub hA))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The affine coordinate line reads out the genuine manifold differential,
applied to the derivative of the actual inverse chart. -/
private theorem lineDerivative (p : M) (z u : E) (hz : z ∈ (chartAt E p).target)
    (F : M → ℝ) (A : E →L[ℝ] ℝ)
    (hF : HasMFDerivAt IBase IReal F ((chartAt E p).symm z) A) :
    HasDerivAt (fun s : ℝ ↦ F ((chartAt E p).symm (z + s • u)))
      (A ((mfderiv IBase IBase (chartAt E p).symm z : E →L[ℝ] E) u)) 0 := by
  have hInv := (((mdifferentiable_chart (I := IBase) p).symm).mdifferentiableAt hz).hasMFDerivAt
  have hComp := (hF.comp z hInv).hasFDerivAt
  have hLine : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z)
  have hbase : z = z + (0 : ℝ) • u := by simp
  exact hComp.comp_hasDerivAt_of_eq (0 : ℝ) hLine hbase

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem inverseChart_surjective (p : M) (z : E) (hz : z ∈ (chartAt E p).target) :
    Function.Surjective (mfderiv IBase IBase (chartAt E p).symm z : E →L[ℝ] E) := by
  let e := chartAt E p
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hCoord := ((mdifferentiable_chart (I := IBase) p).mdifferentiableAt hx).hasMFDerivAt
  let K : E →L[ℝ] E := mfderiv IBase IBase e.symm z
  have hInv : HasMFDerivAt IBase IBase e.symm (e (e.symm z)) K := by
    rw [e.right_inv hz]
    exact (((mdifferentiable_chart (I := IBase) p).symm).mdifferentiableAt hz).hasMFDerivAt
  have hComp := hInv.comp (e.symm z) hCoord
  have hEq : (id : M → M) =ᶠ[𝓝 (e.symm z)] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  have hId : K.comp (mfderiv IBase IBase e (e.symm z)) = ContinuousLinearMap.id ℝ E := by
    rw [← (hComp.congr_of_eventuallyEq hEq).mfderiv]
    exact (hasMFDerivAt_id (I := IBase) (e.symm z)).mfderiv
  intro v
  refine ⟨(mfderiv IBase IBase e (e.symm z) : E →L[ℝ] E) v,?_⟩
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) hId

omit [T2Space M] in
private theorem chartMomentum_eq_actualMetricCovector
    (g : SmoothRiemannianMetric E M) (p : M) (gamma : ℝ → E)
    (hGamma : ContDiffOn ℝ ∞ gamma J) (hMap : MapsTo gamma J (chartAt E p).target)
    (t : ℝ) (ht : t ∈ J) (u : E) :
    chartMomentum g p (gamma t) (derivWithin gamma J t) u =
      metricCovector g.metric (((chartAt E p).symm ∘ gamma) t)
        (intervalVelocity (E := E) ((chartAt E p).symm ∘ gamma) 0 1 t)
        ((mfderiv IBase IBase (chartAt E p).symm (gamma t) : E →L[ℝ] E) u) := by
  let e := chartAt E p
  let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (gamma t)
  have hSymm : MDifferentiableAt IBase IBase e.symm (gamma t) :=
    ((mdifferentiable_chart (I := IBase) p).symm).mdifferentiableAt (hMap ht)
  have hCoord : MDifferentiableWithinAt IReal IBase gamma J t :=
    ((hGamma t ht).differentiableWithinAt (by simp)).mdifferentiableWithinAt
  have hComp : (mfderivWithin IReal IBase (e.symm ∘ gamma) J t : ℝ →L[ℝ] E) =
      K.comp (mfderivWithin IReal IBase gamma J t) :=
    mfderiv_comp_mfderivWithin t hSymm hCoord ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)
  have hModel : (mfderivWithin IReal IBase gamma J t : ℝ →L[ℝ] E) =
      fderivWithin ℝ gamma J t := mfderivWithin_eq_fderivWithin
  have hEval : (mfderivWithin IReal IBase gamma J t : ℝ →L[ℝ] E) (1 : ℝ) =
      derivWithin gamma J t :=
    (congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ)) hModel).trans fderivWithin_derivWithin
  have hV : intervalVelocity (E := E) (e.symm ∘ gamma) 0 1 t = K (derivWithin gamma J t) :=
    (congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ)) hComp).trans (congrArg K hEval)
  let G : LinearMap.BilinForm ℝ E := (g.metric (e.symm (gamma t))).bilinear
  change G (K (derivWithin gamma J t)) (K u) =
    G (intervalVelocity (E := E) (e.symm ∘ gamma) 0 1 t) (K u)
  rw [hV]

/-- Signed intrinsic endpoint derivatives of the literal negative
half squared distance at a single chart-contained, constant-speed
distance realizer. Only differentiability of the actual two slices is
required, not a differentiable choice of other geodesics. -/
theorem actualDistance_signed_partials_of_chartRealizer
    (g : SmoothRiemannianMetric E M) (p : M) (gamma : ℝ → E)
    (hGamma : ContDiffOn ℝ ∞ gamma J) (hMap : MapsTo gamma J (chartAt E p).target) :
    let delta : ℝ → M := (chartAt E p).symm ∘ gamma
    riemannianLength g delta = riemannianDistance g (delta 0) (delta 1) →
    (∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric delta 0 1 t = riemannianLength g delta) →
    MDifferentiableAt IBase IReal
      (fun x : M ↦ negativeHalfSquaredDistance g (x,delta 1)) (delta 0) →
    MDifferentiableAt IBase IReal
      (fun y : M ↦ negativeHalfSquaredDistance g (delta 0,y)) (delta 1) →
    partialX (negativeHalfSquaredDistance g) (delta 0) (delta 1) =
      metricCovector g.metric (delta 0) (intervalVelocity (E := E) delta 0 1 0) ∧
    -partialY (negativeHalfSquaredDistance g) (delta 0) (delta 1) =
      metricCovector g.metric (delta 1) (intervalVelocity (E := E) delta 0 1 1) := by
  intro delta hLen hSpeed hLeft hRight
  let e := chartAt E p
  let f := negativeHalfSquaredDistance g
  let trial (c : ℝ → E) (s : ℝ) := e.symm ∘ vary gamma c s
  let V (c : ℝ → E) (s : ℝ) := f (trial c s 0,trial c s 1)
  let A (c : ℝ → E) (s : ℝ) := -intervalAction g.metric (trial c s) 0 1 / 2
  have hE : intervalAction g.metric delta 0 1 = riemannianDistance g (delta 0) (delta 1) ^ 2 := calc
    _ = ∫ _ in (0 : ℝ)..1, (riemannianLength g delta) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      exact congrArg (fun r : ℝ ↦ r ^ 2) (hSpeed t ht)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,hLen]
  have hMin : IsActionMinimizer g.metric delta 0 1 := by
    rintro eta ⟨hs,h0,h1⟩
    rw [hE,← h0,← h1]
    exact squaredDistance_le_actualAction g eta hs
  let mom (t : ℝ) := chartMomentum g p (gamma t) (derivWithin gamma J t)
  have hInv : ContMDiffOn IBase IBase ∞ e.symm e.target := contMDiffOn_chart_symm
  have hTouch (c : ℝ → E) (hc : ContDiffOn ℝ ∞ c J) {d : ℝ} (hd : HasDerivAt (V c) d 0) :
      d = mom 0 (c 0) - mom 1 (c 1) := by
    have hA : HasDerivAt (A c) (mom 0 (c 0) - mom 1 (c 1)) 0 :=
      minimizing_nativeNegativeAction_hasDerivAt_chartEndpoints g p gamma c
        zero_lt_one hGamma hc hMap hMin
    have hZero : trial c 0 = delta := by
      funext t
      simp only [trial,delta,e,Function.comp_apply,vary,zero_smul,add_zero]
    have hAt : V c 0 = A c 0 := by
      change f (trial c 0 0,trial c 0 1) = -intervalAction g.metric (trial c 0) 0 1 / 2
      rw [hZero,hE]
      rfl
    have hLe : ∀ᶠ s : ℝ in 𝓝 0, A c s ≤ V c s := by
      filter_upwards [vary_mapsTo_eventually e.open_target hGamma.continuousOn hc.continuousOn hMap]
        with s hs
      have hAffine : ContDiffOn ℝ ∞ (vary gamma c s) J := hGamma.add (contDiffOn_const.smul hc)
      have hSmooth := hInv.comp hAffine.contMDiffOn hs
      have hBound := squaredDistance_le_actualAction g (trial c s) hSmooth
      change -intervalAction g.metric (trial c s) 0 1 / 2 ≤
        -(riemannianDistance g (trial c s 0) (trial c s 1)) ^ 2 / 2
      linarith
    exact equal_deriv_of_touching_below hd hA hAt hLe
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  constructor
  · ext v : 1
    let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (gamma 0)
    have hK : Function.Surjective (fun w : E ↦ K w) :=
      inverseChart_surjective p (gamma 0) (hMap h0)
    obtain ⟨u,hu⟩ := hK v
    let c : ℝ → E := fun t ↦ (1 - t) • u
    have hc : ContDiffOn ℝ ∞ c J := (contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const
    have hc0 : c 0 = u := by simp [c]
    have hc1 : c 1 = 0 := by simp [c]
    have hD : HasDerivAt (fun s : ℝ ↦ f (e.symm (gamma 0 + s • u),delta 1))
        (partialX f (delta 0) (delta 1) (K u)) 0 :=
      lineDerivative p (gamma 0) u (hMap h0) (fun x : M ↦ f (x,delta 1))
        (partialX f (delta 0) (delta 1)) hLeft.hasMFDerivAt
    have hDv : HasDerivAt (V c) (partialX f (delta 0) (delta 1) (K u)) 0 := by
      refine hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [V,trial,e,delta,Function.comp_apply,vary,hc0,hc1,smul_zero,add_zero]
    have hRead : partialX f (delta 0) (delta 1) (K u) = mom 0 u := by
      simpa only [hc0,hc1,ContinuousLinearMap.map_zero,sub_zero] using hTouch c hc hDv
    have hLower : mom 0 u =
        metricCovector g.metric (delta 0) (intervalVelocity (E := E) delta 0 1 0) (K u) :=
      chartMomentum_eq_actualMetricCovector g p gamma hGamma hMap 0 h0 u
    have hh := hRead.trans hLower
    change K u = v at hu
    rwa [hu] at hh
  · ext v : 1
    let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (gamma 1)
    have hK : Function.Surjective (fun w : E ↦ K w) :=
      inverseChart_surjective p (gamma 1) (hMap h1)
    obtain ⟨u,hu⟩ := hK v
    let c : ℝ → E := fun t ↦ t • u
    have hc : ContDiffOn ℝ ∞ c J := contDiffOn_id.smul contDiffOn_const
    have hc0 : c 0 = 0 := by simp [c]
    have hc1 : c 1 = u := by simp [c]
    have hD : HasDerivAt (fun s : ℝ ↦ f (delta 0,e.symm (gamma 1 + s • u)))
        (partialY f (delta 0) (delta 1) (K u)) 0 :=
      lineDerivative p (gamma 1) u (hMap h1) (fun y : M ↦ f (delta 0,y))
        (partialY f (delta 0) (delta 1)) hRight.hasMFDerivAt
    have hDv : HasDerivAt (V c) (partialY f (delta 0) (delta 1) (K u)) 0 := by
      refine hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [V,trial,e,delta,Function.comp_apply,vary,hc0,hc1,smul_zero,add_zero]
    have hRead : partialY f (delta 0) (delta 1) (K u) = -mom 1 u := by
      simpa only [hc0,hc1,ContinuousLinearMap.map_zero,zero_sub] using hTouch c hc hDv
    have hLower : mom 1 u =
        metricCovector g.metric (delta 1) (intervalVelocity (E := E) delta 0 1 1) (K u) :=
      chartMomentum_eq_actualMetricCovector g p gamma hGamma hMap 1 h1 u
    have hh : -(partialY f (delta 0) (delta 1) (K u)) =
        metricCovector g.metric (delta 1) (intervalVelocity (E := E) delta 0 1 1) (K u) :=
      (congrArg (fun x : ℝ ↦ -x) hRead).trans ((neg_neg _).trans hLower)
    change K u = v at hu
    rw [hu] at hh
    exact hh

end CannasHarness.Smooth.Ch04DistanceEnvelope
