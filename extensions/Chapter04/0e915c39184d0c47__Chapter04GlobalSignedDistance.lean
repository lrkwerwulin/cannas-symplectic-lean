import CannasHarness.Chapter04CollarTrial

/-! # Signed derivatives of the actual squared distance, arbitrary chart crossings

For any smooth, constant-speed distance-realizing path, separate
endpoint collars suffice. No single chart need contain the trajectory
and no family of nearby minimizers is assumed. The two actual scalar
distance slices must be differentiable at the chosen endpoints. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04SignedDistance
open CannasHarness.Smooth.Ch04DistanceEnvelope
open CannasHarness.Smooth.Ch04IntrinsicRestriction
open CannasHarness.Smooth.Ch04EndpointCollars
open CannasHarness.Smooth.Ch04CollarTrial
open CannasHarness.CannasSix.Ch19
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04GlobalSignedDistance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "J" => Icc (0 : ℝ) 1

private theorem smoothTrial_deriv_matches_distance
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M) (trial : ℝ → ℝ → M)
    (hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1))
    (hSpeed : ∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma)
    (hSame : EqOn (trial 0) gamma J)
    (hSmooth : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (trial s) J)
    {d a : ℝ}
    (hD : HasDerivAt (fun s ↦ negativeHalfSquaredDistance g (trial s 0,trial s 1)) d 0)
    (hA : HasDerivAt (fun s ↦ -intervalAction g.metric (trial s) 0 1 / 2) a 0) :
    d = a := by
  let D (s : ℝ) := negativeHalfSquaredDistance g (trial s 0,trial s 1)
  let A (s : ℝ) := -intervalAction g.metric (trial s) 0 1 / 2
  have hLower : ∀ᶠ s : ℝ in 𝓝 0, A s ≤ D s := by
    filter_upwards [hSmooth] with s hs
    have hBound := squaredDistance_le_actualAction g (trial s) hs
    change -intervalAction g.metric (trial s) 0 1 / 2 ≤
      -(riemannianDistance g (trial s 0) (trial s 1)) ^ 2 / 2
    linarith
  have hE : intervalAction g.metric gamma 0 1 = riemannianDistance g (gamma 0) (gamma 1) ^ 2 := calc
    _ = ∫ _ in (0 : ℝ)..1, (riemannianLength g gamma) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      exact congrArg (fun r : ℝ ↦ r ^ 2) (hSpeed t ht)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,hLen]
  have hEqA := manifoldAction_eqOn (kineticDensity g.metric) zero_le_one hSame
  simp only [kinetic_manifoldAction] at hEqA
  have h0 := hSame (show (0 : ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩)
  have h1 := hSame (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
  have hTouch : D 0 = A 0 := by
    change -(riemannianDistance g (trial 0 0) (trial 0 1)) ^ 2 / 2 =
      -intervalAction g.metric (trial 0) 0 1 / 2
    rw [hEqA,hE,h0,h1]
  have hMin : IsLocalMin (fun s : ℝ ↦ D s - A s) 0 := hLower.mono fun s hs ↦ by
    change D 0 - A 0 ≤ D s - A s
    rw [hTouch,sub_self]
    exact sub_nonneg.mpr hs
  exact sub_eq_zero.mp (hMin.hasDerivAt_eq_zero (hD.sub hA))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem endpoint_lineDerivative
    (p q : M) (u : E) (hq : q ∈ (chartAt E p).source) (f : M → ℝ) (B : E →L[ℝ] ℝ)
    (hF : HasMFDerivAt IBase IReal f q B) :
    let e := chartAt E p
    HasDerivAt (fun s : ℝ ↦ f (e.symm (e q + s • u)))
      (B ((mfderiv IBase IBase e.symm (e q) : E →L[ℝ] E) u)) 0 := by
  intro e
  have hInv := (((mdifferentiable_chart (I := IBase) p).symm).mdifferentiableAt
    (e.map_source hq)).hasMFDerivAt
  have hF' : HasMFDerivAt IBase IReal f (e.symm (e q)) B := by rw [e.left_inv hq]; exact hF
  have hComp := (hF'.comp (e q) hInv).hasFDerivAt
  have hLine : HasDerivAt (fun s : ℝ ↦ e q + s • u) u 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e q))
  have hb : e q = e q + (0 : ℝ) • u := by simp
  exact hComp.comp_hasDerivAt_of_eq (0 : ℝ) hLine hb

omit [T2Space M] in
private theorem chartMomentum_eq_globalVelocity
    (g : SmoothRiemannianMetric E M) (p : M) (gamma : ℝ → M)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hGamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b))
    (hMap : MapsTo gamma (Icc a b) (chartAt E p).source)
    (hSet : Icc a b =ᶠ[𝓝 t] J) (u : E) :
    let e := chartAt E p
    chartMomentum g p (e (gamma t)) (derivWithin (e ∘ gamma) (Icc a b) t) u =
      metricCovector g.metric (gamma t) (intervalVelocity (E := E) gamma 0 1 t)
        ((mfderiv IBase IBase e.symm (e (gamma t)) : E →L[ℝ] E) u) := by
  intro e
  let D : E →L[ℝ] E := mfderiv IBase IBase e (gamma t)
  let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (e (gamma t))
  have hChart := (mdifferentiable_chart (I := IBase) p).mdifferentiableAt (hMap ht)
  have hChain : (mfderivWithin IReal IBase (e ∘ gamma) (Icc a b) t : ℝ →L[ℝ] E) =
      D.comp (mfderivWithin IReal IBase gamma (Icc a b) t) :=
    mfderiv_comp_mfderivWithin t hChart ((hGamma t ht).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt)
  have hModel : (mfderivWithin IReal IBase (e ∘ gamma) (Icc a b) t : ℝ →L[ℝ] E) =
      fderivWithin ℝ (e ∘ gamma) (Icc a b) t := mfderivWithin_eq_fderivWithin
  have hCoord : derivWithin (e ∘ gamma) (Icc a b) t =
      D (intervalVelocity (E := E) gamma a b t) := calc
    _ = (mfderivWithin IReal IBase (e ∘ gamma) (Icc a b) t : ℝ →L[ℝ] E) (1 : ℝ) :=
      ((congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ)) hModel).trans
        fderivWithin_derivWithin).symm
    _ = _ := congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ)) hChain
  have hKD : K.comp D = ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I := IBase) p).symm_comp_deriv (hMap ht)
  have hV : intervalVelocity (E := E) gamma a b t = intervalVelocity (E := E) gamma 0 1 t :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ)) (mfderivWithin_congr_set hSet)
  have hKV : K (derivWithin (e ∘ gamma) (Icc a b) t) =
      intervalVelocity (E := E) gamma 0 1 t := calc
    _ = K (D (intervalVelocity (E := E) gamma a b t)) := congrArg K hCoord
    _ = intervalVelocity (E := E) gamma a b t :=
      DFunLike.congr_fun hKD (intervalVelocity (E := E) gamma a b t)
    _ = _ := hV
  change (g.metric (e.symm (e (gamma t)))).bilinear
      (K (derivWithin (e ∘ gamma) (Icc a b) t)) (K u) =
    (g.metric (gamma t)).bilinear (intervalVelocity (E := E) gamma 0 1 t) (K u)
  rw [e.left_inv (hMap ht),hKV]

/-- HW4.3's two signed partials for the genuine squared distance at
any smooth constant-speed distance realizer. Unlike the one-chart
theorem, this does not restrict the path to one chart. It still does
not assert squared-distance differentiability or construct exp. -/
theorem actualDistance_signed_partials_of_realizer
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hGamma : ContMDiffOn IReal IBase ∞ gamma J)
    (hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1))
    (hSpeed : ∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma)
    (hLeft : MDifferentiableAt IBase IReal
      (fun x : M ↦ negativeHalfSquaredDistance g (x,gamma 1)) (gamma 0))
    (hRight : MDifferentiableAt IBase IReal
      (fun y : M ↦ negativeHalfSquaredDistance g (gamma 0,y)) (gamma 1)) :
    partialX (negativeHalfSquaredDistance g) (gamma 0) (gamma 1) =
      metricCovector g.metric (gamma 0) (intervalVelocity (E := E) gamma 0 1 0) ∧
    -partialY (negativeHalfSquaredDistance g) (gamma 0) (gamma 1) =
      metricCovector g.metric (gamma 1) (intervalVelocity (E := E) gamma 0 1 1) := by
  let f := negativeHalfSquaredDistance g
  constructor
  · obtain ⟨b,h0b,hb1,hMap⟩ := exists_initial_chart_collar (E := E) gamma hGamma.continuousOn
    let p := gamma 0
    let e := chartAt E p
    let z := e ∘ gamma
    let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (e p)
    let D : E →L[ℝ] E := mfderiv IBase IBase e p
    have hp : p ∈ e.source := mem_chart_source E p
    have hKD : K.comp D = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I := IBase) p).symm_comp_deriv hp
    ext v : 1
    let u : E := D v
    have hu : K u = v := DFunLike.congr_fun hKD v
    let trial (s : ℝ) := splice b (e.symm ∘ vary z (fun t ↦ fade 0 b t • u) s) gamma
    obtain ⟨hNear,hEnds,hSame,hAct⟩ :=
      initialChartTrial g gamma hGamma hLen hSpeed p u h0b hb1 hMap
    have hDiff : HasDerivAt (fun s : ℝ ↦ f (e.symm (z 0 + s • u),gamma 1))
        (partialX f (gamma 0) (gamma 1) (K u)) 0 :=
      endpoint_lineDerivative p p u hp (fun x : M ↦ f (x,gamma 1))
        (partialX f (gamma 0) (gamma 1)) hLeft.hasMFDerivAt
    have hDv : HasDerivAt (fun s ↦ f (trial s 0,trial s 1))
        (partialX f (gamma 0) (gamma 1) (K u)) 0 :=
      hDiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        congrArg f (Prod.ext (hEnds s).1 (hEnds s).2))
    have hSlope := smoothTrial_deriv_matches_distance g gamma trial hLen hSpeed hSame hNear hDv hAct
    have hSet : Icc (0 : ℝ) b =ᶠ[𝓝 (0 : ℝ)] J := by
      filter_upwards [gt_mem_nhds h0b] with t ht
      change (0 ≤ t ∧ t ≤ b) = (0 ≤ t ∧ t ≤ 1)
      exact propext ⟨fun hs ↦ ⟨hs.1,hs.2.trans hb1.le⟩,fun hs ↦ ⟨hs.1,ht.le⟩⟩
    have hMomentum := chartMomentum_eq_globalVelocity g p gamma h0b ⟨le_rfl,h0b.le⟩
      (hGamma.mono (Icc_subset_Icc le_rfl hb1.le)) hMap hSet u
    have hh : partialX f (gamma 0) (gamma 1) (K u) =
        metricCovector g.metric (gamma 0) (intervalVelocity (E := E) gamma 0 1 0) (K u) :=
      hSlope.trans hMomentum
    rwa [hu] at hh
  · obtain ⟨a,h0a,ha1,hMap⟩ := exists_terminal_chart_collar (E := E) gamma hGamma.continuousOn
    let p := gamma 1
    let e := chartAt E p
    let z := e ∘ gamma
    let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (e p)
    let D : E →L[ℝ] E := mfderiv IBase IBase e p
    have hp : p ∈ e.source := mem_chart_source E p
    have hKD : K.comp D = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I := IBase) p).symm_comp_deriv hp
    ext v : 1
    let u : E := D v
    have hu : K u = v := DFunLike.congr_fun hKD v
    let trial (s : ℝ) := splice a gamma (e.symm ∘ vary z (fun t ↦ rise a 1 t • u) s)
    obtain ⟨hNear,hEnds,hSame,hAct⟩ :=
      terminalChartTrial g gamma hGamma hLen hSpeed p u h0a ha1 hMap
    have hDiff : HasDerivAt (fun s : ℝ ↦ f (gamma 0,e.symm (z 1 + s • u)))
        (partialY f (gamma 0) (gamma 1) (K u)) 0 :=
      endpoint_lineDerivative p p u hp (fun y : M ↦ f (gamma 0,y))
        (partialY f (gamma 0) (gamma 1)) hRight.hasMFDerivAt
    have hDv : HasDerivAt (fun s ↦ f (trial s 0,trial s 1))
        (partialY f (gamma 0) (gamma 1) (K u)) 0 :=
      hDiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        congrArg f (Prod.ext (hEnds s).1 (hEnds s).2))
    have hSlope := smoothTrial_deriv_matches_distance g gamma trial hLen hSpeed hSame hNear hDv hAct
    have hSet : Icc a (1 : ℝ) =ᶠ[𝓝 (1 : ℝ)] J := by
      filter_upwards [lt_mem_nhds ha1] with t ht
      change (a ≤ t ∧ t ≤ 1) = (0 ≤ t ∧ t ≤ 1)
      exact propext ⟨fun hs ↦ ⟨h0a.le.trans hs.1,hs.2⟩,fun hs ↦ ⟨ht.le,hs.2⟩⟩
    have hMomentum := chartMomentum_eq_globalVelocity g p gamma ha1 ⟨ha1.le,le_rfl⟩
      (hGamma.mono (Icc_subset_Icc h0a.le le_rfl)) hMap hSet u
    have hRightSlope : partialY f (gamma 0) (gamma 1) (K u) =
        -(metricCovector g.metric (gamma 1) (intervalVelocity (E := E) gamma 0 1 1) (K u)) :=
      hSlope.trans (congrArg (fun x : ℝ ↦ -x) hMomentum)
    have hh := (congrArg (fun x : ℝ ↦ -x) hRightSlope).trans (neg_neg _)
    rwa [hu] at hh

end CannasHarness.Smooth.Ch04GlobalSignedDistance
