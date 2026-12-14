import CannasHarness.Chapter30MarkedActualUniformNonlinearRemainder

/-! Identify the actual operator curve with the spatial derivative
of the actual selected nonlinear trajectory. The residual itself
solves a true forced linear equation; the uniform field remainder
and actual 1/8 bound absorb its maximum over the full real clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 560000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

section SpatialDerivative
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedSpatialSmallWindow.selected_residual_uniform
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedPicardLimit F q t-markedPicardLimit F p t-
        markedSelectedVariationalOperator F p t (q-p)‖ ≤ ε*‖q-p‖ := by
  let γ := markedPicardLimit F p
  let A := markedSelectedVariationalCoefficient F p
  let P := markedSelectedVariationalOperator F p
  obtain ⟨d,hd,hRem⟩ := W.spatial_remainder_uniform_at_path hp (half_pos hε)
  obtain ⟨hp0,_,hpSol⟩ := W.picard.limit_solves_unit hp
  have hOper : MarkedNativeVariationalCurve A := W.actual_selected_operator_curve hp
  refine ⟨d/2,half_pos hd,?_⟩
  intro q hq hNear
  let ζ := markedPicardLimit F q
  let R : ℝ → X := fun t => ζ t-γ t-P t (q-p)
  let Err : ℝ → X := fun t => F (ζ t,t)-F (γ t,t)-A t (ζ t-γ t)
  obtain ⟨hq0,hqPath,hqSol⟩ := W.picard.limit_solves_unit hq
  have hR0 : R 0 = 0 := by
    change markedPicardLimit F q 0-markedPicardLimit F p 0-
      markedVariationalOperator A 0 (q-p) = 0
    rw [hq0,hp0,hOper.initial,ContinuousLinearMap.id_apply,sub_self]
  have hRD (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt R (Err t + A t (R t)) I t := by
    have hQ : HasDerivWithinAt ζ (F (ζ t,t)) I t := hqSol t ht
    have hP : HasDerivWithinAt γ (F (γ t,t)) I t := hpSol t ht
    have hOperV : HasDerivWithinAt (fun u => P u (q-p)) (A t (P t (q-p))) I t :=
      hOper.eval_ode (q-p) ht
    have hR := (hQ.sub hP).sub hOperV
    change HasDerivWithinAt R (F (ζ t,t)-F (γ t,t)-A t (P t (q-p))) I t at hR
    refine hR.congr_deriv ?_
    simp only [Err,R,map_sub]
    abel
  have hC : ContinuousOn R I := fun t ht => (hRD t ht).continuousWithinAt
  have hNC : ContinuousOn (fun t => ‖R t‖) I := (continuous_norm (E := X)).comp_continuousOn hC
  have ht0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,ht0⟩ hNC
  let M := ‖R u‖
  have hM (t : ℝ) (ht : t ∈ I) : ‖R t‖ ≤ M := (isMaxOn_iff.mp hmax) t ht
  have hErr (t : ℝ) (ht : t ∈ I) : ‖Err t‖ ≤ (2/3:ℝ)*ε*‖q-p‖ := by
    have hL : ‖ζ t-γ t‖ ≤ (4/3:ℝ)*‖q-p‖ := W.picard.limit_initial_comparison hq hp ht
    have hClose : ‖ζ t-γ t‖ < d := hL.trans_lt <|
      (mul_lt_mul_of_pos_left hNear (by norm_num : (0:ℝ) < 4/3)).trans (by linarith only [hd])
    have hE : ‖Err t‖ ≤ (ε/2)*‖ζ t-γ t‖ := hRem t ht (ζ t) (hqPath.2 ht) hClose
    calc
      _ ≤ (ε/2)*‖ζ t-γ t‖ := hE
      _ ≤ (ε/2)*((4/3:ℝ)*‖q-p‖) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  let C := (2/3:ℝ)*ε*‖q-p‖+(1/8:ℝ)*M
  have hV (t : ℝ) (ht : t ∈ I) : ‖Err t+A t (R t)‖ ≤ C := by
    have hZ : ‖A t (R t)‖ ≤ (1/8:ℝ)*M := by
      calc
        _ ≤ ‖A t‖*‖R t‖ := (A t).le_opNorm (R t)
        _ ≤ (1/8:ℝ)*M :=
          mul_le_mul (W.coefficient_bound hp t ht) (hM t ht) (norm_nonneg _) (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add (hErr t ht) hZ)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hRD hV (convex_Icc 0 1) ht0 hu
  have hu' : ‖u-(0:ℝ)‖ ≤ 1 := by
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2
  have hC0 : 0 ≤ C := by
    unfold C M
    positivity
  have hBound : M ≤ C := by
    rw [hR0,sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hC0 hu')
  have hFin : M ≤ ε*‖q-p‖ := by
    have hN := mul_nonneg hε.le (norm_nonneg (q-p))
    dsimp only [C] at hBound
    nlinarith only [hBound,hN]
  intro t ht
  exact (hM t ht).trans hFin

theorem MarkedSpatialSmallWindow.selected_hasFDerivWithinAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivWithinAt (fun q => markedPicardLimit F q t)
      (markedSelectedVariationalOperator F p t) (Metric.closedBall c (r/2)) p := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,hN⟩ := W.selected_residual_uniform hp hε
  have hδ : Metric.ball p d ∈ 𝓝[Metric.closedBall c (r/2)] p :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hd)
  filter_upwards [self_mem_nhdsWithin (s := Metric.closedBall c (r/2)),hδ] with q hq hNear
  have hNear' : ‖q-p‖ < d := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  exact hN q hq hNear' t ht

theorem MarkedSpatialSmallWindow.selected_hasFDerivAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun q => markedPicardLimit F q t)
      (markedSelectedVariationalOperator F p t) p := by
  have hN : Metric.closedBall c (r/2) ∈ 𝓝 p :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hp) Metric.ball_subset_closedBall
  exact (W.selected_hasFDerivWithinAt (Metric.ball_subset_closedBall hp) ht).hasFDerivAt hN

end SpatialDerivative

section ActualSignedPencil
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

/-- The actual original selected evaluation has its advertised
spatial Fréchet derivative at every initial point of a common
(possibly smaller) invariant open entry, not just at the mark.
Continuity of this derivative in its parameters, and a smooth
flow/time-one diffeomorphism, are not claimed here. -/
theorem exists_actual_marked_offmark_spatial_derivative
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      ∀ p ∈ markedInvariantCurveEntry RR c r,
        MarkedNativeVariationalCurve (markedSelectedVariationalCoefficient F p) ∧
          ∀ t ∈ I, HasFDerivAt (fun q => markedPicardLimit F q t)
            (markedSelectedVariationalOperator F p t) p := by
  let c : V := (x,0)
  obtain ⟨r,hD,W⟩ := exists_actual_marked_small_variational_window ρ η h hx
  let S := markedInvariantCurveEntry RR c r
  have hAct : Continuous (fun z : G × V => RR z.1 z.2) :=
    splitLinearRepresentation_continuous ρ η hρ hη
  have hO : IsOpen S := compactLinearInvariantCore_isOpen RR _ hAct Metric.isOpen_ball
  have hc : c ∈ S := by
    intro g
    have hEq : RR g c = c := by
      change RR g (x,0) = (x,0)
      rw [splitLinearRepresentation_apply,hFix g,map_zero]
    rw [hEq]
    exact Metric.mem_ball_self (half_pos W.picard.radiusPos)
  refine ⟨r,W,hD,hO,hc,?_⟩
  intro p hp
  have hB : p ∈ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _ hp
  exact ⟨W.actual_selected_operator_curve (Metric.ball_subset_closedBall hB),
    fun _ ht => W.selected_hasFDerivAt hB ht⟩

end ActualSignedPencil
end Cannas.ActualCoisotropicAffine
