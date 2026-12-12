import CannasHarness.Chapter19ActualHW14SphereShortArc
import CannasHarness.Chapter19ActualHW14SphereAngleLength
import CannasHarness.Chapter19ActualHW14PiecewiseMinimum

/-! Homework 14 (8): the shorter great-circle arc for the induced round
metric, its endpoint distance over all piecewise-smooth paths, and its
uniqueness among constant-speed minimizing paths on the original sphere. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19HW14

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n+1)]
local notation "S" => Metric.sphere (0 : E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ES" => EuclideanSpace ℝ (Fin n)
local notation "G" => unitSphereInducedMetric (E := E) (n := n)

theorem unitSphere_angle_le_smooth_bookArcLength {γ : ℝ → S} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn IR (𝓡 n) ∞ γ (Icc a b)) :
    sphereAngle (γ a : E) (γ b : E) ≤ bookArcLength G γ a b := by
  rw [unitSphere_bookArcLength_eq_ambient_integral hab hγ]
  exact sphereAngle_le_ambient_speed_integral
    (fun t => sphereInclusion_norm (γ t)) hab (unitSphere_ambient_contDiffOn hγ)

theorem unitSphere_angle_le_piecewise_bookArcLength {γ : ℝ → S} {a b : ℝ} (hab : a < b)
    (hγ : BookPiecewiseSmoothPath (E := ES) γ a b) :
    sphereAngle (γ a : E) (γ b : E) ≤ bookArcLength G γ a b := by
  obtain ⟨k,t,ht,ha,hb,hs⟩ := hγ
  obtain ⟨α,hα,hαa,hαb,_,_,hL⟩ := exists_book_flattened_finite_partition G γ t ht hs
  have hEq := hL.trans (bookArcLength_from_every_piecewise_smooth_partition G γ t ht hs).symm
  have h := unitSphere_angle_le_smooth_bookArcLength hab hα.contMDiffOn
  have h0 : α a = γ a := by simpa only [ha] using hαa
  have h1 : α b = γ b := by simpa only [hb] using hαb
  rw [ha,hb] at hEq
  rwa [h0,h1,hEq] at h

theorem actualSphereShortArc_bookArcLength (p q : S) (hne : (p : E) ≠ -(q : E)) :
    bookArcLength G (actualSphereShortArc p q hne) 0 1 = sphereAngle (p : E) (q : E) := by
  unfold bookArcLength
  calc
    (∫ t in (0:ℝ)..1, bookSpeed G (actualSphereShortArc p q hne) 0 1 t) =
        ∫ _ in (0:ℝ)..1, sphereAngle (p : E) (q : E) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      exact actualSphereShortArc_bookSpeed p q hne zero_lt_one ⟨ht.1.le,ht.2.le⟩
    _ = _ := by simp

theorem unitSphere_bookRiemannianDistance_eq_angle (p q : S)
    (hne : (p : E) ≠ -(q : E)) :
    bookRiemannianDistance G 0 1 p q = sphereAngle (p : E) (q : E) := by
  let A := {r | ∃ γ : ℝ → S, γ 0 = p ∧ γ 1 = q ∧
    BookPiecewiseSmoothPath (E := ES) γ 0 1 ∧ r = bookArcLength G γ 0 1}
  have hmem : sphereAngle (p : E) (q : E) ∈ A :=
    ⟨actualSphereShortArc p q hne,actualSphereShortArc_zero p q hne,
      actualSphereShortArc_one p q hne,
      bookSmooth_is_piecewise zero_lt_one (actualSphereShortArc_smooth p q hne).contMDiffOn,
      (actualSphereShortArc_bookArcLength p q hne).symm⟩
  have hlow : ∀ r ∈ A, sphereAngle (p : E) (q : E) ≤ r := by
    rintro r ⟨γ,ha,hb,hγ,rfl⟩
    simpa only [ha,hb] using unitSphere_angle_le_piecewise_bookArcLength zero_lt_one hγ
  change sInf A = sphereAngle (p : E) (q : E)
  exact le_antisymm (csInf_le ⟨_,hlow⟩ hmem) (le_csInf ⟨_,hmem⟩ hlow)

private theorem unitSphere_fixed_speed_length_on_subinterval {γ : ℝ → S} {k a b : ℝ}
    (h0 : 0 ≤ a) (h1 : b ≤ 1) (hab : a < b)
    (hfixed : EqOn (bookSpeed G γ 0 1) (fun _ => k) (Icc 0 1)) :
    bookArcLength G γ a b = (b-a)*k := by
  unfold bookArcLength
  calc
    (∫ t in a..b, bookSpeed G γ a b t) = ∫ _ in a..b, k := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab.le
      intro t ht
      have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hm : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (h0.trans_lt ht.1) (ht.2.trans_le h1)
      have he : bookSpeed G γ a b t = bookSpeed G γ 0 1 t := by
        simp only [bookSpeed,bookSpeedSquared,bookVelocity,mfderivWithin_of_mem_nhds hn,
          mfderivWithin_of_mem_nhds hm]
      rw [he]
      exact hfixed ⟨(h0.trans_lt ht.1).le,(ht.2.trans_le h1).le⟩
    _ = (b-a)*k := by simp [smul_eq_mul]

theorem unitSphere_constant_speed_minimizer_eq_shorter_arc
    {p q : S} (hne : (p : E) ≠ -(q : E)) {γ : ℝ → S}
    (hγ : BookSmoothEndpointPath (E := ES) γ 0 1 p q)
    (hk : ∃ k : ℝ, EqOn (bookSpeed G γ 0 1) (fun _ => k) (Icc 0 1))
    (hmin : bookArcLength G γ 0 1 = bookRiemannianDistance G 0 1 p q) :
    EqOn γ (actualSphereShortArc p q hne) (Icc 0 1) := by
  obtain ⟨k,hk⟩ := hk
  let A := sphereAngle (p : E) (q : E)
  have hkA : k = A := by
    rw [unitSphere_bookRiemannianDistance_eq_angle p q hne] at hmin
    simpa only [sub_zero,one_mul,hmin] using
      (unitSphere_fixed_speed_length_on_subinterval (γ := γ) le_rfl le_rfl zero_lt_one hk).symm
  have hfixed : EqOn (bookSpeed G γ 0 1) (fun _ => A) (Icc 0 1) := by rwa [hkA] at hk
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | ht0
  · subst t
    exact hγ.1.trans (actualSphereShortArc_zero p q hne).symm
  rcases eq_or_lt_of_le ht.2 with he | ht1
  · subst t
    exact hγ.2.1.trans (actualSphereShortArc_one p q hne).symm
  have hs : ContMDiffOn IR (𝓡 n) ∞ γ (Icc 0 1) := hγ.2.2
  have hL : sphereAngle (p : E) (γ t : E) ≤ t*A := by
    have h := unitSphere_angle_le_smooth_bookArcLength ht0
      (hs.mono (Icc_subset_Icc le_rfl ht.2))
    rw [unitSphere_fixed_speed_length_on_subinterval le_rfl ht.2 ht0 hfixed,sub_zero,hγ.1] at h
    exact h
  have hR : sphereAngle (γ t : E) (q : E) ≤ (1-t)*A := by
    have h := unitSphere_angle_le_smooth_bookArcLength ht1
      (hs.mono (Icc_subset_Icc ht.1 le_rfl))
    rw [unitSphere_fixed_speed_length_on_subinterval ht.1 le_rfl ht1 hfixed,hγ.2.1] at h
    exact h
  have hp : ‖(p : E)‖ = 1 := sphereInclusion_norm p
  have hq : ‖(q : E)‖ = 1 := sphereInclusion_norm q
  have hr : ‖(γ t : E)‖ = 1 := sphereInclusion_norm (γ t)
  have htau : A ≤ sphereAngle (p : E) (γ t : E) + sphereAngle (γ t : E) (q : E) :=
    sphereAngle_triangle hp hr hq
  have heq : A = sphereAngle (p : E) (γ t : E) + sphereAngle (γ t : E) (q : E) := by
    nlinarith only [hL,hR,htau]
  have hpar : sphereAngle (p : E) (γ t : E) = t*A := by
    nlinarith only [hL,hR,htau]
  apply Subtype.ext
  change (γ t : E) = sphereAmbientShortArc (p : E) (q : E) t
  by_cases he : p = q
  · subst q
    have hA0 : A = 0 := sphereAngle_self hp
    have hrp : (p : E) = (γ t : E) := by
      by_contra hne'
      have hpos := (sphereAngle_pos_iff_ne hp hr).mpr hne'
      rw [hpar,hA0,mul_zero] at hpos
      exact (lt_irrefl _ hpos).elim
    rw [sphereAmbientShortArc_self hp]
    exact hrp.symm
  have hA0 : 0 < A := (sphereAngle_pos_iff_ne hp hq).2 (fun h => he (Subtype.ext h))
  have hApi : A < Real.pi := (sphereAngle_lt_pi_iff_ne_neg hp hq).2 hne
  have hr0 : 0 < sphereAngle (p : E) (γ t : E) := hpar.symm ▸ mul_pos ht0 hA0
  have hrA : sphereAngle (p : E) (γ t : E) < A := hpar.symm ▸ mul_lt_of_lt_one_left hA0 ht1
  have h := sphereAngle_equality_shorter_arc_aux hp hq hr hr0 hrA hApi heq
  rw [hpar] at h
  exact h

/-- The constructed shorter arc is a genuine minimizing geodesic, and any
smooth geodesic in the book's constant-speed shortest-path sense agrees. -/
theorem homework14_8_actual_shorter_arc (p q : S) (hne : (p : E) ≠ -(q : E)) :
    BookSmoothEndpointPath (E := ES) (actualSphereShortArc p q hne) 0 1 p q ∧
    BookSmoothActionMinimum G (actualSphereShortArc p q hne) 0 1 p q ∧
    (∀ γ : ℝ → S, BookSmoothEndpointPath (E := ES) γ 0 1 p q →
      BookSmoothActionMinimum G γ 0 1 p q → EqOn γ (actualSphereShortArc p q hne) (Icc 0 1)) := by
  have hP : BookSmoothEndpointPath (E := ES) (actualSphereShortArc p q hne) 0 1 p q :=
    ⟨actualSphereShortArc_zero p q hne,actualSphereShortArc_one p q hne,
      (actualSphereShortArc_smooth p q hne).contMDiffOn⟩
  have hS : EqOn (bookSpeed G (actualSphereShortArc p q hne) 0 1)
      (fun _ => sphereAngle (p : E) (q : E)) (Icc 0 1) :=
    fun _ ht => actualSphereShortArc_bookSpeed p q hne zero_lt_one ht
  refine ⟨hP,?_⟩
  constructor
  · apply (homework14_action_minimum_iff_constant_speed_and_distance G zero_lt_one hP).2
    exact ⟨⟨_,hS⟩, (actualSphereShortArc_bookArcLength p q hne).trans
      (unitSphere_bookRiemannianDistance_eq_angle p q hne).symm⟩
  · intro γ hγ hmin
    obtain ⟨hk,hL⟩ :=
      (homework14_action_minimum_iff_constant_speed_and_distance G zero_lt_one hγ).1 hmin
    exact unitSphere_constant_speed_minimizer_eq_shorter_arc hne hγ hk hL

#print axioms unitSphere_angle_le_piecewise_bookArcLength
#print axioms unitSphere_bookRiemannianDistance_eq_angle
#print axioms unitSphere_constant_speed_minimizer_eq_shorter_arc
#print axioms homework14_8_actual_shorter_arc
end CannasHarness.Smooth.Ch19HW14
