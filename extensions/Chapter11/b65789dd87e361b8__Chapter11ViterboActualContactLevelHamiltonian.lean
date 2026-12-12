import CannasHarness.Chapter11ViterboActualSphereGaugeRadialDerivative
import CannasHarness.Chapter11ViterboActualConvexThresholdCutoff

/-! Calibrate the cutoff on an explicit compact annulus using the actual
minimum/maximum bounds of the positive radius and the exact unit level
of the quadratic tail. Its global unit level is the original graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualContactLevelHamiltonian
open Ch11ActualPositiveSphereRadialGraph Ch11ViterboActualSphereGauge
  Ch11ViterboActualSphereGaugeRadialDerivative Ch11ViterboActualNonresonantHamiltonianCutoff
  Ch11ViterboActualQuadraticTailGradient Ch11ViterboActualConvexThresholdCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

theorem actual_viterbo_gauge_and_quadratic_agree_side_off_annulus (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (ell : ℝ≥0) (he : (0:ℝ)<ell) :
    ∃ K : Set E,IsCompact K ∧ K⊆(({0}:Set E)ᶜ) ∧
      ∀ x∉K,
        (actualViterboSphereGauge r x<1 ∧ ((ell:ℝ)/2)*‖x‖^2<1) ∨
        (1<actualViterboSphereGauge r x ∧ 1<((ell:ℝ)/2)*‖x‖^2) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨a,ha,haL⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_forall_le'
    hR.continuous.continuousOn (a:=(0:ℝ)) (fun p _=>hr p)
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (univ : Set S)).bddAbove_image hR.continuous.continuousOn
  have hbU (p : S) : r p≤b := hb (mem_image_of_mem r (mem_univ p))
  let q := Real.sqrt (2/(ell:ℝ))
  have hq : 0<q := Real.sqrt_pos.2 (div_pos (by norm_num) he)
  have hqq : ((ell:ℝ)/2)*q^2=1 := by
    rw [Real.sq_sqrt (div_nonneg (by norm_num) he.le)]
    field_simp [he.ne']
  have hcoef : 0<(ell:ℝ)/2 := div_pos he (by norm_num)
  let c := min a q
  let d := max b q
  let K : Set E := {x : E | c≤‖x‖} ∩ closedBall 0 d
  have hC : 0<c := lt_min ha hq
  have hComp : IsCompact K := (isCompact_closedBall (0:E) d).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  have hNe : K⊆(({0}:Set E)ᶜ) := by
    intro x hx
    change x≠0
    rintro rfl
    have h0 : c≤‖(0:E)‖ := hx.1
    rw [norm_zero] at h0
    exact hC.not_ge h0
  refine ⟨K,hComp,hNe,?_⟩
  intro x hx
  by_cases hsmall : ‖x‖<c
  · left
    have hqx : ‖x‖<q := hsmall.trans_le (min_le_right _ _)
    have hpw : ‖x‖^2<q^2 := pow_lt_pow_left₀ hqx (norm_nonneg _) (by decide)
    refine ⟨?_,(mul_lt_mul_of_pos_left hpw hcoef).trans_eq hqq⟩
    by_cases hx0 : x=0
    · subst x
      simp [actualViterboSphereGauge]
    · let p := actualViterboUnitDirection x hx0
      have hm : ‖x‖<r p := (hsmall.trans_le (min_le_left _ _)).trans_le (haL p (mem_univ p))
      have hi : ‖x‖/r p<1 := (div_lt_one (hr p)).2 hm
      rw [actualViterboSphereGauge,dif_pos hx0]
      change (‖x‖/r p)^2<1
      simpa only [one_pow] using
        (pow_lt_pow_left₀ hi (div_nonneg (norm_nonneg _) (hr p).le) (n:=2) (by decide))
  · right
    have hcX : c≤‖x‖ := le_of_not_gt hsmall
    have hdX : d<‖x‖ := lt_of_not_ge (fun hh=>hx ⟨hcX,mem_closedBall_zero_iff.2 hh⟩)
    have hqx : q<‖x‖ := (le_max_right _ _).trans_lt hdX
    have hpw : q^2<‖x‖^2 := pow_lt_pow_left₀ hqx hq.le (by decide)
    have hx0 : x≠0 := norm_ne_zero_iff.mp (hq.trans hqx).ne'
    let p := actualViterboUnitDirection x hx0
    have hm : r p<‖x‖ := ((hbU p).trans (le_max_left _ _)).trans_lt hdX
    have hi : 1<‖x‖/r p := (one_lt_div (hr p)).2 hm
    refine ⟨?_,hqq.symm.trans_lt (mul_lt_mul_of_pos_left hpw hcoef)⟩
    rw [actualViterboSphereGauge,dif_pos hx0]
    change 1<(‖x‖/r p)^2
    simpa only [one_pow] using (pow_lt_pow_left₀ hi zero_le_one (n:=2) (by decide))

theorem actual_viterbo_exact_contact_level_hamiltonian (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (T : ℝ) (hT : 0<T) :
    ∃ (U : Set E) (H : E→ℝ) (p : E→E) (ell L k : ℝ≥0) (B : ℝ),
      IsOpen U ∧ range (actualWeinsteinSphereRadialGraph r)⊆U ∧
      EqOn H (actualViterboSphereGauge r) U ∧
      {x : E | H x=1}=range (actualWeinsteinSphereRadialGraph r) ∧
      ContDiff ℝ ∞ H ∧ H 0=0 ∧ p 0=0 ∧
      (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧
      (∀ x : E,H x=1→inner ℝ (p x) x=2) ∧
      LipschitzWith L p ∧ L<k ∧ ((k:ℝ)+(ell:ℝ)≠0) ∧
      (∀ x,‖p x-(ell:ℝ)•x‖≤B) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(ell:ℝ)*T) := by
  let ell : ℝ≥0 := ⟨actualViterboOddSlope T 0,(actual_viterbo_odd_slope_pos T hT 0).le⟩
  have he : (0:ℝ)<ell := actual_viterbo_odd_slope_pos T hT 0
  let g := actualViterboSphereGauge r
  obtain ⟨K,hK,hKW,hSide⟩ := actual_viterbo_gauge_and_quadratic_agree_side_off_annulus r hr hR ell he
  obtain ⟨U,f,hU,hKU,hF,hS,hSup,hEq,hLev⟩ :=
    actual_viterbo_convex_threshold_cutoff hK isOpen_compl_singleton hKW g
      (actual_viterbo_gauge_contDiffOn_punctured r hr hR) ell 1 hSide
  let H := actualViterboQuadraticTailHamiltonian ell f
  let p := actualViterboQuadraticTailGradient ell f
  have heq : {x : E | H x=1}=range (actualWeinsteinSphereRadialGraph r) :=
    hLev.trans (actual_viterbo_gauge_one_level_eq_graph r hr)
  have hc : ContDiff ℝ ∞ H := hF.add (contDiff_const.mul (contDiff_norm_sq ℝ (E:=E)))
  obtain ⟨hD,⟨L,hL⟩,⟨B,hB⟩,hExt⟩ := actual_viterbo_quadratic_tail_analytic_hypotheses ell f hF hS
  obtain ⟨k,hk,hnk⟩ := actual_viterbo_exists_large_nonresonant_shift T hT L
  have hn0 : (0:E)∉tsupport f := by
    intro hx
    exact (hSup hx) rfl
  have hZero := hExt 0 hn0
  have hU' : {x : E | H x=1}⊆U := by
    intro x hx
    apply hKU
    by_contra hKx
    have hg : g x=1 := by
      have ht : x∈{x : E | g x=1} := hLev ▸ hx
      exact ht
    rcases hSide x hKx with ⟨h,_⟩|⟨h,_⟩
    · exact h.ne hg
    · exact h.ne' hg
  have hRad (x : E) (hx : H x=1) : inner ℝ (p x) x=2 := by
    have hxu := hU' hx
    have hNear : H=ᶠ[𝓝 x]g := Filter.mem_of_superset (hU.mem_nhds hxu) fun y hy=>hEq hy
    have hxg : g x=1 := (hEq hxu).symm.trans hx
    have hh := (actual_viterbo_gauge_unit_level_regular r hr hR x hxg).2.1
    change innerSL ℝ (p x) x=2
    rw [←(hD x).fderiv,hNear.fderiv_eq]
    exact hh
  refine ⟨U,H,p,ell,L,k,B,hU,heq ▸ hU',hEq,heq,hc,?_,?_,hD,hRad,hL,hk,
    (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg k) he).ne',hB,hnk,
    actual_viterbo_odd_slope_nonresonant T hT 0⟩
  · simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using hZero.1
  · simpa only [smul_zero] using hZero.2

#print axioms actual_viterbo_gauge_and_quadratic_agree_side_off_annulus
#print axioms actual_viterbo_exact_contact_level_hamiltonian
end CannasHarness.Smooth.Ch11ViterboActualContactLevelHamiltonian
