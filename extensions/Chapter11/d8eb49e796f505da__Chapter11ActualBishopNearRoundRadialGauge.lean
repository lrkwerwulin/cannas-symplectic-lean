import CannasHarness.Chapter11ActualBishopNearRoundDirection
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue

/-! The exact early boundary graph and a genuine normalized radial gauge
including the center. A larger controlled early snapshot supplies the side
of a connected continuation, not a separately assumed side certificate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Function
open scoped NNReal Topology
namespace CannasHarness.Ch11ActualNearRoundBishop

/-- A true real operator-norm bound on an extension of the same
corotating multiplier supplies the boundary control, using straight
segments inside the actual disk. No extension is asserted to exist. -/
theorem actual_bishop_quarter_control_from_real_extension {rho : ℝ}
    (g : ActualBoundaryUnit → ℂ) (C : ℂ → ℂ)
    (h0 : C 0 = 1) (hSame : ∀ u : ActualBoundaryUnit, C (u:ℂ) = actualBishopCorotating rho g u)
    (hDiff : ∀ x ∈ Metric.closedBall (0:ℂ) 1, DifferentiableAt ℝ C x)
    (hDer : ∀ x ∈ Metric.closedBall (0:ℂ) 1, ‖fderiv ℝ C x‖ ≤ (1:ℝ)/4) :
    (∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4) ∧
      LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g) := by
  have hball (u : ActualBoundaryUnit) : (u:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, actual_boundary_unit_norm u] using
      (le_refl (1:ℝ))
  have hconv := convex_closedBall (0:ℂ) 1
  constructor
  · intro u
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le hDiff hDer
      (Metric.mem_closedBall_self (by norm_num)) (hball u)
    simpa only [hSame u,h0,sub_zero,actual_boundary_unit_norm u,mul_one] using h
  · refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le hDiff hDer (hball v) (hball u)
    simp only [Subtype.dist_eq, dist_eq_norm]
    change ‖actualBishopCorotating rho g u - actualBishopCorotating rho g v‖
      ≤ ((1/4:ℝ≥0):ℝ) * ‖(u:ℂ) - (v:ℂ)‖
    norm_num
    simpa only [hSame u,hSame v] using h

section ExactGraph

variable {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g))

def actualBishopNearRoundRadius (v : ActualBoundaryUnit) : ℝ :=
  ‖g ((actualBishopDirectionHomeomorph g hclose hlip).symm v)‖

theorem actual_bishop_near_round_radius_continuous (hg : Continuous g) :
    Continuous (actualBishopNearRoundRadius g hclose hlip) :=
  (hg.comp (actualBishopDirectionHomeomorph g hclose hlip).symm.continuous).norm

theorem actual_bishop_near_round_radius_bounds (hrho : 0 < rho) (v : ActualBoundaryUnit) :
    (3:ℝ)*rho/4 ≤ actualBishopNearRoundRadius g hclose hlip v ∧
      actualBishopNearRoundRadius g hclose hlip v ≤ (5:ℝ)*rho/4 :=
  actual_bishop_early_trace_shell hrho g hclose ((actualBishopDirectionHomeomorph g hclose hlip).symm v)

theorem actual_bishop_early_boundary_has_literal_radial_graph (hrho : 0 < rho) :
    Set.range g =
      Set.range (fun v => actualBishopNearRoundRadius g hclose hlip v • (v : ℂ)) := by
  let e := actualBishopDirectionHomeomorph g hclose hlip
  have he (u : ActualBoundaryUnit) : ‖g u‖ • (e u : ℂ) = g u :=
    actual_bishop_direction_scaled_returns hrho g hclose u
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨e u,?_⟩
    change ‖g (e.symm (e u))‖ • (e u : ℂ) = g u
    rw [e.symm_apply_apply]
    exact he u
  · rintro ⟨v,rfl⟩
    refine ⟨e.symm v,?_⟩
    change g (e.symm v) = ‖g (e.symm v)‖ • (v : ℂ)
    calc
      g (e.symm v) = ‖g (e.symm v)‖ • (e (e.symm v) : ℂ) := (he (e.symm v)).symm
      _ = _ := by rw [e.apply_symm_apply]

end ExactGraph

def actualBishopUnitOf (z : ℂ) (hz : z ≠ 0) : ActualBoundaryUnit :=
  ⟨actualBoundaryNormalize z, mem_sphere_zero_iff_norm.mpr (actual_boundary_normalize_norm hz)⟩

def actualBishopRadialGauge (r : ActualBoundaryUnit → ℝ) (z : ℂ) : ℝ :=
  if hz : z = 0 then 0 else ‖z‖ / r (actualBishopUnitOf z hz)

theorem actual_bishop_radial_gauge_zero (r : ActualBoundaryUnit → ℝ) :
    actualBishopRadialGauge r 0 = 0 := by simp [actualBishopRadialGauge]

theorem actual_bishop_normalize_radial_point (v : ActualBoundaryUnit) {s : ℝ} (hs : 0 < s) :
    actualBoundaryNormalize (s • (v : ℂ)) = (v : ℂ) := by
  rw [actualBoundaryNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    actual_boundary_unit_norm v, mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem actual_bishop_radial_gauge_eq_one_iff (r : ActualBoundaryUnit → ℝ)
    (hr : ∀ v, 0 < r v) (z : ℂ) :
    actualBishopRadialGauge r z = 1 ↔ z ∈ Set.range (fun v => r v • (v:ℂ)) := by
  constructor
  · intro he
    have hz : z ≠ 0 := by
      intro hh
      rw [hh, actual_bishop_radial_gauge_zero] at he
      exact zero_ne_one he
    rw [actualBishopRadialGauge, dif_neg hz] at he
    have he' : ‖z‖ = r (actualBishopUnitOf z hz) := by
      exact (div_eq_iff (hr _).ne').1 he |>.trans (one_mul _)
    refine ⟨actualBishopUnitOf z hz,?_⟩
    change r (actualBishopUnitOf z hz) • (actualBishopUnitOf z hz : ℂ) = z
    rw [← he']
    exact actual_boundary_normalize_returns z
  · rintro ⟨v,rfl⟩
    have hh : r v • (v:ℂ) ≠ 0 := smul_ne_zero (hr v).ne' (actual_boundary_unit_ne_zero v)
    rw [actualBishopRadialGauge,dif_neg hh]
    have hdir : actualBishopUnitOf (r v • (v:ℂ)) hh = v :=
      Subtype.ext (actual_bishop_normalize_radial_point v (hr v))
    rw [hdir,norm_smul,Real.norm_eq_abs,abs_of_pos (hr v),actual_boundary_unit_norm v,mul_one,
      div_self (hr v).ne']

theorem actual_bishop_radial_gauge_bounds (r : ActualBoundaryUnit → ℝ)
    {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ v, m ≤ r v) (hhi : ∀ v, r v ≤ M) (z : ℂ) :
    ‖z‖ / M ≤ actualBishopRadialGauge r z ∧
      actualBishopRadialGauge r z ≤ ‖z‖ / m := by
  by_cases h : z = 0
  · simp [h, actual_bishop_radial_gauge_zero]
  · rw [actualBishopRadialGauge, dif_neg h]
    exact ⟨div_le_div_of_nonneg_left (norm_nonneg _) (hm.trans_le (hlo _)) (hhi _),
      div_le_div_of_nonneg_left (norm_nonneg _) hm (hlo _)⟩

theorem actual_bishop_radial_gauge_continuous_through_center
    (r : ActualBoundaryUnit → ℝ) (hr : Continuous r) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ v, m ≤ r v) : Continuous (actualBishopRadialGauge r) := by
  have hpos : ∀ v, 0 < r v := fun v => hm.trans_le (hlo v)
  let P : Set ℂ := {0}ᶜ
  have hopen : IsOpen P := isClosed_singleton.isOpen_compl
  have hP (x : P) : (x : ℂ) ≠ 0 := by
    simpa only [P, Set.mem_compl_iff, Set.mem_singleton_iff] using x.property
  let D : P → ActualBoundaryUnit := fun x => actualBishopUnitOf x.val (hP x)
  have hN : Continuous (fun x : P => ‖(x:ℂ)‖) := continuous_subtype_val.norm
  have hInv : Continuous (fun x : P => ‖(x:ℂ)‖⁻¹) :=
    hN.inv₀ (fun x => norm_ne_zero_iff.mpr (hP x))
  have hD : Continuous D := (hInv.smul continuous_subtype_val).subtype_mk _
  have hcon : ContinuousOn (actualBishopRadialGauge r) P := by
    refine continuousOn_iff_continuous_restrict.mpr ?_
    convert hN.div (hr.comp hD) (fun x => (hpos (D x)).ne') using 1
    funext x
    exact dif_neg (hP x)
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, actual_bishop_radial_gauge_zero]
    have hge (z : ℂ) : 0 ≤ actualBishopRadialGauge r z := by
      by_cases hn : z = 0
      · simp [hn, actual_bishop_radial_gauge_zero]
      · rw [actualBishopRadialGauge, dif_neg hn]
        exact div_nonneg (norm_nonneg _) (hpos _).le
    have hle (z : ℂ) : actualBishopRadialGauge r z ≤ ‖z‖ / m := by
      by_cases hn : z = 0
      · simp [hn, actual_bishop_radial_gauge_zero]
      · rw [actualBishopRadialGauge, dif_neg hn]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlo _)
    refine squeeze_zero hge hle ?_
    simpa using (((continuous_norm.div_const m).continuousAt :
      ContinuousAt (fun z : ℂ => ‖z‖ / m) 0).tendsto)
  · have hzP : z ∈ P := by
      simpa only [P,Set.mem_compl_iff,Set.mem_singleton_iff] using hz
    exact (hcon z hzP).continuousAt (hopen.mem_nhds hzP)

section SameFamily

variable {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]

/-- Genuine chart-level separation for a prescribed continuation,
including the fact that its points are nonzero. A second controlled
physical scale gives an exterior witness, not an assumed side. -/
theorem actual_bishop_two_scales_separate_connected_same_trace
    {rho sigma : ℝ} (hrho : 0 < rho) (hsigma : 0 < sigma)
    (hscale : 5*rho < 3*sigma)
    (earlier initial : ActualBoundaryUnit → ℂ)
    (he : ∀ u, ‖actualBishopCorotating rho earlier u - 1‖ ≤ (1:ℝ)/4)
    (hs : ∀ u, ‖actualBishopCorotating sigma initial u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho earlier))
    (late : I → ℂ) (hLate : Continuous late)
    (havoid : ∀ i, late i ∉ Set.range earlier)
    (hsame : ∃ i u, late i = initial u) :
    ∀ i, (3:ℝ)*rho/4 < ‖late i‖ := by
  let r := actualBishopNearRoundRadius earlier he hlip
  let q := actualBishopRadialGauge r
  have hp : 0 < (3:ℝ)*rho/4 := by linarith
  have hP : 0 < (5:ℝ)*rho/4 := by linarith
  have hBounds := actual_bishop_near_round_radius_bounds earlier he hlip hrho
  have hr : ∀ v, 0 < r v := fun v => hp.trans_le (hBounds v).1
  have hEarly : Continuous earlier := by
    have hprod : Continuous (fun u : ActualBoundaryUnit =>
        (rho : ℂ) * (u : ℂ) * actualBishopCorotating rho earlier u) :=
      (continuous_const.mul continuous_subtype_val).mul hlip.continuous
    convert hprod using 1
    funext u
    exact (actual_bishop_corotating_returns hrho earlier u).symm
  have hq : Continuous q := actual_bishop_radial_gauge_continuous_through_center r
    (actual_bishop_near_round_radius_continuous earlier he hlip hEarly) hp (fun v => (hBounds v).1)
  have hqBounds := fun z => actual_bishop_radial_gauge_bounds r hp
    (fun v => (hBounds v).1) (fun v => (hBounds v).2) z
  have hgraph := actual_bishop_early_boundary_has_literal_radial_graph earlier he hlip hrho
  obtain ⟨i0,u0,hi0⟩ := hsame
  have hanchor : 1 < q (late i0) := by
    have hseed := (actual_bishop_early_trace_shell hsigma initial hs u0).1
    have hseed' : (5:ℝ)*rho/4 < ‖late i0‖ := by rw [hi0]; linarith
    exact ((lt_div_iff₀ hP).mpr (by simpa only [one_mul] using hseed')).trans_le
      (hqBounds (late i0)).1
  intro i
  have hx : 1 < q (late i) := by
    by_contra! hn
    obtain ⟨j,_,hj⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ i)
      (Set.mem_univ i0) (hq.comp hLate).continuousOn
      (show (1:ℝ) ∈ Icc (q (late i)) (q (late i0)) from ⟨hn,hanchor.le⟩)
    have hhit := (actual_bishop_radial_gauge_eq_one_iff r hr (late j)).1 hj
    apply havoid j
    rwa [hgraph]
  have hdiv := hx.trans_le (hqBounds (late i)).2
  simpa only [one_mul] using (lt_div_iff₀ hp).1 hdiv

/-- An actual collapsing early family supplies the small physical scale.
Convergence of its values at one fixed true circle point suffices; no
positive separation or independently prescribed radius ratio is assumed. -/
theorem actual_bishop_collapsing_early_family_supplies_separation
    {A : Type*} {l : Filter A} [NeBot l] (rho : A → ℝ)
    (earlier : A → ActualBoundaryUnit → ℂ)
    (hpos : ∀ a, 0 < rho a)
    (he : ∀ a u, ‖actualBishopCorotating (rho a) (earlier a) u - 1‖ ≤ (1:ℝ)/4)
    (hELip : ∀ a, LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating (rho a) (earlier a)))
    (uFixed : ActualBoundaryUnit) (hcollapse : Tendsto (fun a => earlier a uFixed) l (𝓝 0))
    {sigma : ℝ} (hsigma : 0 < sigma) (initial : ActualBoundaryUnit → ℂ)
    (hs : ∀ u, ‖actualBishopCorotating sigma initial u - 1‖ ≤ (1:ℝ)/4)
    (late : I → ℂ) (hLate : Continuous late)
    (havoid : ∀ a i, late i ∉ Set.range (earlier a))
    (hsame : ∃ i u, late i = initial u) :
    ∃ a, 0 < (3:ℝ)*rho a/4 ∧ ∀ i, (3:ℝ)*rho a/4 < ‖late i‖ := by
  have hsmall : (0:ℝ) < 9*sigma/20 := by linarith
  have hN : Tendsto (fun a => ‖earlier a uFixed‖) l (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using
      ((continuous_norm.continuousAt : ContinuousAt (fun z : ℂ => ‖z‖) 0).tendsto.comp hcollapse)
  have hevent : ∀ᶠ a in l, ‖earlier a uFixed‖ < 9*sigma/20 :=
    hN.eventually (gt_mem_nhds hsmall)
  obtain ⟨a,ha⟩ := hevent.exists
  have hfloor := (actual_bishop_early_trace_shell (hpos a) (earlier a) (he a) uFixed).1
  have hscale : 5*rho a < 3*sigma := by linarith
  refine ⟨a,by linarith [hpos a],?_⟩
  exact actual_bishop_two_scales_separate_connected_same_trace (hpos a) hsigma hscale
    (earlier a) initial (he a) hs (hELip a) late hLate (havoid a) hsame

end SameFamily

#print axioms actual_bishop_quarter_control_from_real_extension
#print axioms actual_bishop_near_round_radius_bounds
#print axioms actual_bishop_early_boundary_has_literal_radial_graph
#print axioms actual_bishop_radial_gauge_eq_one_iff
#print axioms actual_bishop_radial_gauge_continuous_through_center
#print axioms actual_bishop_two_scales_separate_connected_same_trace
#print axioms actual_bishop_collapsing_early_family_supplies_separation
end CannasHarness.Ch11ActualNearRoundBishop
