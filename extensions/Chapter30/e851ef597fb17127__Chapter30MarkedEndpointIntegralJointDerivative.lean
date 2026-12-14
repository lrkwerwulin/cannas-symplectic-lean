import CannasHarness.Chapter30MarkedEndpointParameterRemainder

/-! Joint parameter/time differentiation of the actual finite-mesh
primitive. At the time endpoints this is a derivative within the
same closed clock, using its true directional FTC and spatial bound. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)

omit [NormedSpace ℝ X] in
theorem marked_clock_integral_slice_continuousOn
    {S : Set X} {F : X × ℝ → Y} (hF : ContinuousOn F (T(S))) {p : X} (hp : p ∈ S) :
    ContinuousOn (fun t => markedClockParameterIntegral F (p,t)) I := by
  have hP := marked_endpoint_integral_continuousOn isCompact_Icc (convex_Icc 0 1)
    (marked_closed_clock_slice_continuousOn hF hp)
  have hM : MapsTo (fun t : ℝ => ((0:ℝ),t)) I (I ×ˢ I) :=
    fun _ ht => ⟨left_mem_Icc.2 zero_le_one,ht⟩
  exact hP.comp (continuous_const.prodMk continuous_id).continuousOn hM

omit [NormedSpace ℝ X] in
theorem marked_clock_integral_joint_continuousOn
    {S : Set X} {F : X × ℝ → Y} (hF : ContinuousOn F (T(S))) :
    ContinuousOn (markedClockParameterIntegral F) (T(S)) := by
  apply marked_continuousOn_of_relative_norm_estimate
  intro z hz ε hε
  let a := ε/2
  have ha : 0 < a := half_pos hε
  obtain ⟨d,hd,hD⟩ := marked_relative_product_norm_oscillation hF hz.1 ha
  obtain ⟨e,he,hT⟩ := marked_fixed_clock_norm_oscillation
    (marked_clock_integral_slice_continuousOn hF hz.1) hz.2 ha
  refine ⟨min d e,lt_min hd he,?_⟩
  intro y hy hNear
  have hₓ : ‖y.1-z.1‖ < d := by
    have h : ‖y.1-z.1‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    exact (h.trans_lt hNear).trans_le (min_le_left _ _)
  have hₜ : ‖y.2-z.2‖ < e := by
    have h : ‖y.2-z.2‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    exact (h.trans_lt hNear).trans_le (min_le_right _ _)
  have h0 : (0:ℝ) ∈ I := left_mem_Icc.2 zero_le_one
  have hSpace : ‖markedClockParameterIntegral F y-markedClockParameterIntegral F (z.1,y.2)‖ ≤ a := by
    have h := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 1)
      (marked_closed_clock_slice_continuousOn hF hy.1) (marked_closed_clock_slice_continuousOn hF hz.1)
      h0 hy.2 (C := a) (fun t ht =>
        (hD y.1 hy.1 hₓ _ (markedClockBetween_mapsTo (convex_Icc 0 1) h0 hy.2 ht)).le)
    rw [sub_zero,abs_of_nonneg hy.2.1] at h
    exact h.trans (mul_le_of_le_one_left ha.le hy.2.2)
  have hClock := hT y.2 hy.2 hₜ
  calc
    _ ≤ ‖markedClockParameterIntegral F y-markedClockParameterIntegral F (z.1,y.2)‖+
        ‖markedClockParameterIntegral F (z.1,y.2)-markedClockParameterIntegral F z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (markedClockParameterIntegral F y)
        (markedClockParameterIntegral F (z.1,y.2)) (markedClockParameterIntegral F z)
    _ < a+a := add_lt_add_of_le_of_lt hSpace hClock
    _ = ε := by dsimp only [a]; ring

def markedClockIntegralDifferential (F : X × ℝ → Y)
    (A : X × ℝ → X →L[ℝ] Y) (z : X × ℝ) : X × ℝ →L[ℝ] Y :=
  (markedClockParameterIntegral A z).comp (ContinuousLinearMap.fst ℝ X ℝ)+
    (ContinuousLinearMap.snd ℝ X ℝ).smulRight (F z)

omit [CompleteSpace Y] in
theorem marked_clock_integral_differential_apply (F : X × ℝ → Y)
    (A : X × ℝ → X →L[ℝ] Y) (z v : X × ℝ) :
    markedClockIntegralDifferential F A z v =
      markedClockParameterIntegral A z v.1+v.2 • F z := by
  simp [markedClockIntegralDifferential]

omit [NormedSpace ℝ X] in
private theorem marked_clock_integral_time_remainder
    {S : Set X} {F : X × ℝ → Y} (hF : ContinuousOn F (T(S))) {p : X} (hp : p ∈ S)
    {t : ℝ} (ht : t ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ s ∈ I, ‖s-t‖ < d →
      ‖markedClockParameterIntegral F (p,s)-markedClockParameterIntegral F (p,t)-(s-t) • F (p,t)‖ ≤
        ε*‖s-t‖ := by
  have hTime : HasDerivWithinAt (fun s => markedClockParameterIntegral F (p,s)) (F (p,t)) I t :=
    marked_endpoint_integral_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
      (marked_closed_clock_slice_continuousOn hF hp) (left_mem_Icc.2 zero_le_one) ht
  have hO := hasDerivWithinAt_iff_isLittleO.mp hTime
  rw [Asymptotics.isLittleO_iff] at hO
  have hE : {s : ℝ | ‖markedClockParameterIntegral F (p,s)-markedClockParameterIntegral F (p,t)-
    (s-t) • F (p,t)‖ ≤ ε*‖s-t‖} ∈ 𝓝[I] t := hO (c := ε) hε
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp hE
  exact ⟨d,hd,fun s hs hNear => hD ⟨Metric.mem_ball.2 ((dist_eq_norm s t).trans_lt hNear),hs⟩⟩

theorem marked_clock_integral_joint_hasFDerivWithinAt
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → Y} {A : X × ℝ → X →L[ℝ] Y}
    (hF : ContinuousOn F (T(S))) (hA : ContinuousOn A (T(S)))
    (hD : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => F (q,t)) (A (p,t)) p)
    {z : X × ℝ} (hz : z ∈ T(S)) :
    HasFDerivWithinAt (markedClockParameterIntegral F) (markedClockIntegralDifferential F A z) (T(S)) z := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let a := ε/3
  have ha : 0 < a := by dsimp only [a]; linarith only [hε]
  obtain ⟨d,hd,hD'⟩ := marked_compact_clock_integral_spatial_remainder hS hF hA hD hz.1 ha
  obtain ⟨e,he,hA'⟩ := marked_fixed_clock_norm_oscillation
    (marked_clock_integral_slice_continuousOn hA hz.1) hz.2 ha
  obtain ⟨d',hd',hT⟩ := marked_clock_integral_time_remainder hF hz.1 hz.2 ha
  let ρ := min d (min e d')
  have hρ : 0 < ρ := lt_min hd (lt_min he hd')
  have hN : Metric.ball z ρ ∈ 𝓝[T(S)] z := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hρ)
  filter_upwards [self_mem_nhdsWithin (s := T(S)),hN] with y hy hNear
  let u := y.1-z.1
  let τ := y.2-z.2
  have hn : ‖y-z‖ < ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  have hu : ‖u‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hτ : ‖τ‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have huD : ‖u‖ < d := (hu.trans_lt hn).trans_le (min_le_left _ _)
  have hτE : ‖τ‖ < e := (hτ.trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτD : ‖τ‖ < d' := (hτ.trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let J := markedClockParameterIntegral F
  let L₁ := markedClockParameterIntegral A (z.1,y.2)
  let L₀ := markedClockParameterIntegral A z
  let v := F z
  have h₁ : ‖J y-J (z.1,y.2)-L₁ u‖ ≤ a*‖u‖ := hD' y.1 hy.1 huD y.2 hy.2
  have hlo : ‖L₁-L₀‖ < a := hA' y.2 hy.2 hτE
  have h₂ : ‖(L₁-L₀) u‖ ≤ a*‖u‖ := ((L₁-L₀).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hlo.le (norm_nonneg u))
  have h₃ : ‖J (z.1,y.2)-J z-τ • v‖ ≤ a*‖τ‖ := hT y.2 hy.2 hτD
  rw [marked_clock_integral_differential_apply]
  change ‖J y-J z-(L₀ u+τ • v)‖ ≤ ε*‖y-z‖
  have hx : J y-J z-(L₀ u+τ • v) =
      (J y-J (z.1,y.2)-L₁ u)+(L₁-L₀) u+(J (z.1,y.2)-J z-τ • v) := by
    rw [sub_apply]
    abel
  rw [hx]
  calc
    _ ≤ ‖J y-J (z.1,y.2)-L₁ u‖+‖(L₁-L₀) u‖+‖J (z.1,y.2)-J z-τ • v‖ :=
      (norm_add_le ((J y-J (z.1,y.2)-L₁ u)+(L₁-L₀) u) (J (z.1,y.2)-J z-τ • v)).trans
        (add_le_add (norm_add_le (J y-J (z.1,y.2)-L₁ u) ((L₁-L₀) u)) le_rfl)
    _ ≤ a*‖u‖+a*‖u‖+a*‖τ‖ := add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ a*‖y-z‖+a*‖y-z‖+a*‖y-z‖ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu ha.le) (mul_le_mul_of_nonneg_left hu ha.le))
        (mul_le_mul_of_nonneg_left hτ ha.le)
    _ = ε*‖y-z‖ := by dsimp only [a]; ring

end Cannas.ActualCoisotropicAffine
