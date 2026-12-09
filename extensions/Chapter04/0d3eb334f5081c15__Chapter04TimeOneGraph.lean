import CannasHarness.Chapter04MetricIdentification
import CannasHarness.Chapter04GlobalSignedDistance

/-! # The actual signed graph and the geodesic time-one readout

The source assumes that the prescribed complete initial-state
trajectories minimize. Here the necessary unit-interval scope is
typed explicitly, together with the initial-value compatibility of
any smooth normalized distance realizer. These are genuine inputs
about the curves, not an assumed graph equation or differentiability
of a selected family of minimizers. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
open Set
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04SignedDistance
open CannasHarness.Smooth.Ch04GlobalSignedDistance
open CannasHarness.Smooth.Ch04MetricIdentification

namespace CannasHarness.Smooth.Ch04TimeOneGraph

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "J" => Icc (0 : ℝ) 1
local notation "TM" => TangentBundle IBase M
local notation "CM" => CotangentBundle E M

/-- Genuine initial-value trajectories on the book interval. No claim
is made that these data follow from completeness. The last field is
the precise compatibility to be discharged by identifying the
geodesic equation and its true initial-value uniqueness. -/
structure RealizingInitialTrajectories (g : SmoothRiemannianMetric E M) where
  path : TM → ℝ → M
  initial_state : ∀ w, initialTangentState (path w) = w
  smooth_path : ∀ w, ContMDiffOn IReal IBase ∞ (path w) J
  length_eq_distance : ∀ w,
    riemannianLength g (path w) = riemannianDistance g (path w 0) (path w 1)
  normalized_speed : ∀ w t, t ∈ Ioo (0 : ℝ) 1 →
    intervalSpeed g.metric (path w) 0 1 t = riemannianLength g (path w)
  agrees_with_realizer : ∀ (w : TM) (gamma : ℝ → M), initialTangentState gamma = w →
    ContMDiffOn IReal IBase ∞ gamma J →
    riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1) →
    (∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma) →
    EqOn (path w) gamma J

/-- The time-one map conjugated by the actual metric identification.
This function includes both the terminal position and terminal velocity. -/
def cotangentTimeOne (g : SmoothRiemannianMetric E M) (H : RealizingInitialTrajectories g)
    (xi : CM) : CM :=
  metricBundleEquiv g.metric (timeOneReadout H.path ((metricBundleEquiv g.metric).symm xi))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem terminalTangentState_congr {gamma delta : ℝ → M}
    (h : EqOn gamma delta J) :
    terminalTangentState (E := E) gamma = terminalTangentState (E := E) delta := by
  let v : TangentBundle IReal ℝ := ⟨1, (1 : ℝ)⟩
  change tangentMapWithin IReal IBase gamma J v = tangentMapWithin IReal IBase delta J v
  exact tangentMapWithin_congr h v ⟨zero_le_one,le_rfl⟩

private theorem family_point_signed (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g)
    (hLeft : ∀ x y : M, MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (z,y)) x)
    (hRight : ∀ x y : M, MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (x,z)) y)
    (p : M × M) :
    partialX (negativeHalfSquaredDistance g) p.1 p.2 = initialCovector g F p ∧
      -partialY (negativeHalfSquaredDistance g) p.1 p.2 = terminalCovector g F p := by
  let gamma := F.path p
  have hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1) := by
    simpa only [gamma,F.start_at p,F.end_at p] using F.length_eq_distance p
  have hL : MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (z,gamma 1)) (gamma 0) := by
    simpa only [gamma,F.start_at p,F.end_at p] using hLeft p.1 p.2
  have hR : MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (gamma 0,z)) (gamma 1) := by
    simpa only [gamma,F.start_at p,F.end_at p] using hRight p.1 p.2
  have hs := actualDistance_signed_partials_of_realizer g gamma (F.smooth_path p) hLen
    (F.const_speed p) hL hR
  let f := negativeHalfSquaredDistance g
  let v0 : E := intervalVelocity (E := E) gamma 0 1 0
  let v1 : E := intervalVelocity (E := E) gamma 0 1 1
  let Q (x y : M) : Prop := partialX f x y = metricCovector g.metric x v0 ∧
    -partialY f x y = metricCovector g.metric y v1
  have hAt : Q (gamma 0) (gamma 1) := hs
  change Q p.1 p.2
  exact (congrArg₂ Q (F.start_at p) (F.end_at p)).mp hAt

/-- The book's genuine signed generating relation is the graph of the
time-one map under the true metric identification, conditional on
actual normalized endpoint realizers, their initial-value compatibility,
and differentiability of the actual two squared-distance slices. This
does not assert either the existence or smoothness of such a flow. -/
theorem generatingCotangentRelation_eq_timeOneGraph (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (H : RealizingInitialTrajectories g)
    (hLeft : ∀ x y : M, MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (z,y)) x)
    (hRight : ∀ x y : M, MDifferentiableAt IBase IReal
      (fun z : M ↦ negativeHalfSquaredDistance g (x,z)) y) :
    generatingCotangentRelation (negativeHalfSquaredDistance g) =
      Set.range (fun xi : CM ↦ (xi,cotangentTimeOne g H xi)) := by
  ext pair
  rcases pair with ⟨xi,eta⟩
  constructor
  · intro h
    let p : M × M := (xi.proj,eta.proj)
    have hPair : metricEndpointPair g F p = (xi,eta) := by
      rcases xi with ⟨x,a⟩
      rcases eta with ⟨y,b⟩
      change a = partialX (negativeHalfSquaredDistance g) x y ∧
        b = -partialY (negativeHalfSquaredDistance g) x y at h
      have hs := family_point_signed g F hLeft hRight (x,y)
      exact Prod.ext
        (congrArg (fun v : CotangentFiber E M x ↦ (⟨x,v⟩ : CM)) (hs.1.symm.trans h.1.symm))
        (congrArg (fun v : CotangentFiber E M y ↦ (⟨y,v⟩ : CM)) (hs.2.symm.trans h.2.symm))
    let gamma := F.path p
    let w : TM := initialTangentState gamma
    have hEnds := (metricEndpointPair_eq_lowered_states g F p).symm.trans hPair
    have hA : metricBundleEquiv g.metric w = xi := congrArg Prod.fst hEnds
    have hB : metricBundleEquiv g.metric (terminalTangentState gamma) = eta := congrArg Prod.snd hEnds
    have hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1) := by
      simpa only [gamma,F.start_at p,F.end_at p] using F.length_eq_distance p
    have hT : timeOneReadout H.path w = terminalTangentState gamma :=
      terminalTangentState_congr (H.agrees_with_realizer w gamma rfl (F.smooth_path p) hLen (F.const_speed p))
    refine ⟨xi,Prod.ext rfl ?_⟩
    change metricBundleEquiv g.metric (timeOneReadout H.path ((metricBundleEquiv g.metric).symm xi)) = eta
    rw [← hA,Equiv.symm_apply_apply,hT]
    exact hB
  · rintro ⟨a,ha⟩
    rw [← ha]
    let w := (metricBundleEquiv g.metric).symm a
    let gamma := H.path w
    have hS := actualDistance_signed_partials_of_realizer g gamma (H.smooth_path w)
      (H.length_eq_distance w) (H.normalized_speed w) (hLeft (gamma 0) (gamma 1))
      (hRight (gamma 0) (gamma 1))
    have hGraph :
        (metricBundleEquiv g.metric (initialTangentState gamma),
         metricBundleEquiv g.metric (terminalTangentState gamma)) ∈
          generatingCotangentRelation (negativeHalfSquaredDistance g) := by
      rw [metricBundleEquiv_apply,metricBundleEquiv_apply]
      exact ⟨hS.1.symm,hS.2.symm⟩
    have hInit : metricBundleEquiv g.metric (initialTangentState gamma) = a := by
      change metricBundleEquiv g.metric (initialTangentState (H.path w)) = a
      rw [H.initial_state w]
      exact (metricBundleEquiv g.metric).apply_symm_apply a
    rw [hInit] at hGraph
    exact hGraph

end CannasHarness.Smooth.Ch04TimeOneGraph
