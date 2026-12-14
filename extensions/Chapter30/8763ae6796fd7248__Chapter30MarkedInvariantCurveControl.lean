import CannasHarness.Chapter30MarkedUniformSmallField
import CannasHarness.Chapter30MarkedClosedBallBarrier

/-! A true invariant initial core and quantitative controls for
already given actual candidate trajectories of the original marked
field. This supplies a genuine trapping argument and uniqueness,
not existence of an off-slice trajectory or a time-one map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

section Definitions
variable {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0:ℝ) 1)
local notation "K" => (Icc (-1:ℝ) 2)

def markedUnitCurveSolves (F : X × ℝ → X) (γ : ℝ → X) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt γ (F (γ t,t)) I t

def markedInvariantCurveEntry (R : G →* X ≃L[ℝ] X) (c : X) (r : ℝ) : Set X :=
  compactLinearInvariantCore R (Metric.ball c (r/2))

def markedInvariantCurveMargin (R : G →* X ≃L[ℝ] X) (c : X) (r : ℝ) : Set X :=
  compactLinearInvariantCore R (Metric.ball c (3*r/4))

/-- All curve quantifiers use their original actual derivative,
not a weaker approximation or manufactured time-one map. -/
structure MarkedInvariantUnitCurveControl (R : G →* X ≃L[ℝ] X)
    (c : X) (r : ℝ) (F : X × ℝ → X) (D : Set (X × ℝ)) : Prop where
  radiusPos : 0 < r
  entryOpen : IsOpen (markedInvariantCurveEntry R c r)
  marginOpen : IsOpen (markedInvariantCurveMargin R c r)
  centerEntry : c ∈ markedInvariantCurveEntry R c r
  entrySubset : markedInvariantCurveEntry R c r ⊆ markedInvariantCurveMargin R c r
  marginJoint : markedInvariantCurveMargin R c r ×ˢ K ⊆ D
  entryInvariant : ∀ g : G, MapsTo (R g) (markedInvariantCurveEntry R c r) (markedInvariantCurveEntry R c r)
  marginInvariant : ∀ g : G, MapsTo (R g) (markedInvariantCurveMargin R c r) (markedInvariantCurveMargin R c r)
  trap : ∀ γ : ℝ → X, markedUnitCurveSolves F γ → γ 0 ∈ markedInvariantCurveEntry R c r →
    ∀ t ∈ I, γ t ∈ markedInvariantCurveMargin R c r
  transformedSolves : ∀ (γ : ℝ → X), markedUnitCurveSolves F γ →
    γ 0 ∈ markedInvariantCurveEntry R c r → ∀ g : G, markedUnitCurveSolves F (fun t => R g (γ t))
  comparison : ∀ γ η : ℝ → X, markedUnitCurveSolves F γ → markedUnitCurveSolves F η →
    γ 0 ∈ markedInvariantCurveEntry R c r → η 0 ∈ markedInvariantCurveEntry R c r →
    ∀ s ∈ I, ∀ t ∈ I, ‖γ t-η t‖ ≤ (4/3:ℝ)*‖γ s-η s‖

theorem MarkedInvariantUnitCurveControl.equal_at_one_time
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {F : X × ℝ → X} {D : Set (X × ℝ)}
    (H : MarkedInvariantUnitCurveControl R c r F D)
    {γ η : ℝ → X} (hγ : markedUnitCurveSolves F γ) (hη : markedUnitCurveSolves F η)
    (hγ₀ : γ 0 ∈ markedInvariantCurveEntry R c r) (hη₀ : η 0 ∈ markedInvariantCurveEntry R c r)
    {s : ℝ} (hs : s ∈ I) (he : γ s = η s) :
    EqOn γ η I := by
  intro t ht
  have h := H.comparison γ η hγ hη hγ₀ hη₀ s hs t ht
  rw [he,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Definitions

section ActualField
variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0:ℝ) 1)
local notation "K" => (Icc (-1:ℝ) 2)

/-- The same actual field and chart as the signed affine pencil.
For a fixed original marked center, two true compact-action
invariant shrinks are constructed and quantitative trapping
and uniqueness established for supplied actual curves. -/
theorem exists_actual_invariant_marked_unit_curve_control
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    ∃ r : ℝ, MarkedInvariantUnitCurveControl R (x,0) r
      (markedRelativeMoserVector B δ α) (markedPencilLocus B δ (markedRadialCore O)) := by
  let c : X := (x,0)
  let F := markedRelativeMoserVector B δ α
  let D := markedPencilLocus B δ (markedRadialCore O)
  obtain ⟨r,hr,hD,_,hL,hSize⟩ :=
    exists_actual_marked_buffered_spatial_lipschitz ρ η h hx (by norm_num : (0:ℝ) < 1/4)
  let A := markedInvariantCurveEntry R c r
  let W := markedInvariantCurveMargin R c r
  have hAK : Continuous (fun q : G × X => R q.1 q.2) :=
    splitLinearRepresentation_continuous ρ η hρ hη
  have hAo : IsOpen A :=
    compactLinearInvariantCore_isOpen R _ hAK Metric.isOpen_ball
  have hWo : IsOpen W :=
    compactLinearInvariantCore_isOpen R _ hAK Metric.isOpen_ball
  have hA : A ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset R _
  have hW : W ⊆ Metric.ball c (3*r/4) := compactLinearInvariantCore_subset R _
  have hR0 (g : G) : R g c = c := by
    change R g (x,0) = (x,0)
    rw [splitLinearRepresentation_apply,hFix g,map_zero]
  have hc : c ∈ A := by
    intro g
    rw [hR0 g]
    exact Metric.mem_ball_self (by linarith)
  have hAW : A ⊆ W := by
    intro p hp g
    exact Metric.ball_subset_ball (by linarith : r/2 ≤ 3*r/4) (hp g)
  have hBall : Metric.ball c (3*r/4) ⊆ Metric.closedBall c r :=
    fun p hp => Metric.mem_closedBall.2 ((Metric.mem_ball.1 hp).le.trans (by linarith))
  have hWK : W ×ˢ K ⊆ D := fun p hp => hD ⟨hBall (hW hp.1),hp.2⟩
  have hTime : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  have hBasic (γ : ℝ → X) (hγ : markedUnitCurveSolves F γ)
      (hγ₀ : γ 0 ∈ Metric.ball c (r/2)) (t : ℝ) (ht : t ∈ I) :
      γ t ∈ Metric.ball c (3*r/4) := by
    have hStart : ‖γ 0-c‖ < r/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hγ₀
    have hSpeed (s : ℝ) (hs : s ∈ I) (hq : γ s ∈ Metric.closedBall c r) :
        ‖F (γ s,s)‖ ≤ r/4 := by
      have hq' : ‖γ s-c‖ ≤ r := by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
      have he := hSize (γ s) hq s (hTime hs)
      exact he.trans (by linarith)
    have hv := marked_first_hit_closedBall_barrier hr hγ hStart hSpeed t ht
    simpa only [Metric.mem_ball,dist_eq_norm] using hv
  have hBase (γ : ℝ → X) (hγ : markedUnitCurveSolves F γ) (hγ₀ : γ 0 ∈ A)
      (t : ℝ) (ht : t ∈ I) : γ t ∈ Metric.closedBall c r :=
    hBall (hBasic γ hγ (hA hγ₀) t ht)
  have hTranslate (γ : ℝ → X) (hγ : markedUnitCurveSolves F γ) (hγ₀ : γ 0 ∈ A)
      (g : G) : markedUnitCurveSolves F (fun t => R g (γ t)) := by
    intro t ht
    let L : X →L[ℝ] X := (R g).toContinuousLinearMap
    have hG : HasFDerivAt L L (γ t) := L.hasFDerivAt
    have hv := hG.comp_hasDerivWithinAt t (hγ t ht)
    have he : F (R g (γ t),t) = R g (F (γ t,t)) :=
      h.fieldCovariance g (γ t) t (hD ⟨hBase γ hγ hγ₀ t ht,hTime ht⟩)
    change HasDerivWithinAt (fun s => R g (γ s)) (R g (F (γ t,t))) I t at hv
    rwa [← he] at hv
  have hTrap (γ : ℝ → X) (hγ : markedUnitCurveSolves F γ) (hγ₀ : γ 0 ∈ A)
      (t : ℝ) (ht : t ∈ I) : γ t ∈ W := by
    intro g
    exact hBasic (fun s => R g (γ s)) (hTranslate γ hγ hγ₀ g) (hγ₀ g) t ht
  refine ⟨r,hr,hAo,hWo,hc,hAW,hWK,compactLinearInvariantCore_mapsTo R _,
    compactLinearInvariantCore_mapsTo R _,hTrap,hTranslate,?_⟩
  intro γ ζ hγ hζ hγ₀ hζ₀
  exact marked_unit_curve_two_time_comparison hγ hζ
    (fun t ht => hL t (hTime ht) (γ t) (hBase γ hγ hγ₀ t ht) (ζ t) (hBase ζ hζ hζ₀ t ht))

end ActualField

section LiteralMarkedCurve
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)

/-- Constant trajectories on the original marks actually solve
the original field equation. There is deliberately no existence
claim here for nonconstant trajectories. -/
theorem actual_marked_constant_unit_curve
    {O : Set X} {B δ : X → Two} {α : X → Cov} (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) :
    markedUnitCurveSolves (markedRelativeMoserVector B δ α) (fun _ : ℝ => (x,0)) := by
  intro t _
  rw [(h.markJet x t hx).1]
  exact (hasDerivAt_const t ((x,0) : X)).hasDerivWithinAt

end LiteralMarkedCurve
end Cannas.ActualCoisotropicAffine
