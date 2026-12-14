import CannasHarness.Chapter19ActualConstraintLocalVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Necessary constrained Newton balances for the actual finite-particle
action. The testing family is constructed using only a local chart and
a genuine time-bump; there is no one-chart assumption on the full path. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff Manifold Topology Interval

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

variable {n : ℕ}

def ActualConstrainedStationary (S : Set (Config n)) (m : Fin n → ℝ) (V : Config n → ℝ)
    (q : ℝ → Config n) (a b : ℝ) : Prop :=
  ∀ (r : ℝ) (G : ℝ × ℝ → Config n), 0 < r →
    ContDiffOn ℝ ∞ G (rectangle r a b) →
    MapsTo G (rectangle r a b) S →
    EqOn (fun t => G (0,t)) q (window a b) →
    FixedEnds G r a b →
    HasDerivAt (fun e => actualParticleAction m V (fun t => G (e,t)) a b) 0 0

private theorem actual_residual_smooth {m : Fin n → ℝ} {V : Config n → ℝ}
    {q : ℝ → Config n} {a b : ℝ} (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hq : ContDiffOn ℝ ∞ q (window a b)) :
    ContDiffOn ℝ ∞ (particleNewtonResidual m V q a b) (window a b) := by
  have hv : ContDiffOn ℝ ∞ (derivWithin q (window a b)) (window a b) :=
    hq.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have ha : ContDiffOn ℝ ∞ (derivWithin (derivWithin q (window a b)) (window a b))
      (window a b) := hv.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  exact ((massMomentum m).contDiff.comp_contDiffOn ha).add
    ((hV.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hq)

private theorem actual_residual_eqOn {m : Fin n → ℝ} {V : Config n → ℝ}
    {q q' : ℝ → Config n} {a b : ℝ} (h : EqOn q q' (window a b)) :
    EqOn (particleNewtonResidual m V q a b) (particleNewtonResidual m V q' a b) (window a b) := by
  have hd : EqOn (derivWithin q (window a b)) (derivWithin q' (window a b)) (window a b) :=
    fun _ ht => derivWithin_congr h (h ht)
  intro t ht
  simp only [particleNewtonResidual, h ht, derivWithin_congr hd (hd ht)]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ, H) ∞ S]
local notation "IChart" => 𝓘(ℝ, H)
local notation "T" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, Config n)

def chartResidual (p : S) (q : ℝ → S) (m : Fin n → ℝ) (V : Config n → ℝ)
    (a b : ℝ) (w : H) (t : ℝ) : ℝ :=
  particleNewtonResidual m V (fun s => (q s).val) a b t
    (fderiv ℝ (chartInclusion p) (chartAt H p (q t)) w)

private theorem chartResidual_smooth (p : S) (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (w : H) {K : Set ℝ}
    (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hh : K ⊆ window a b) (hU : MapsTo q K (chartAt H p).source) :
    ContDiffOn ℝ ∞ (chartResidual p q m V a b w) K := by
  have hp := (constraint_chart_inclusion_smooth p hS).fderiv_of_isOpen
    (m := ∞) (chartAt H p).open_target (by simp)
  have hη := constraint_coordinate_path_smooth p (hq.mono hh) hU
  have hJ := (hp.comp hη (fun t ht => (chartAt H p).map_source (hU ht))).clm_apply
    (contDiffOn_const (c := w))
  exact ((actual_residual_smooth hab hV (constraint_curve_ambient_smooth hS hq)).mono hh).clm_apply hJ

theorem actual_constrained_stationarity_chart_residual_interior (p : S) (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (w : H) {t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hstat : ActualConstrainedStationary S m V (fun t => (q t).val) a b)
    (hsource : q t₀ ∈ (chartAt H p).source) :
    chartResidual p q m V a b w t₀ = 0 := by
  let q₀ := fun t : ℝ => (q t).val
  let g := chartResidual p q m V a b w
  let R := particleNewtonResidual m V q₀ a b
  have htW : t₀ ∈ window a b := Ioo_subset_Icc_self ht₀
  obtain ⟨d₀, hd₀, hqd₀⟩ :=
    exists_constraint_chart_time_window p (hq.continuousOn t₀ htW) hsource
  let d := min d₀ (min (t₀-a) (b-t₀))
  have hd : 0 < d := lt_min hd₀ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  have hd₁ : d ≤ t₀-a := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ b-t₀ := (min_le_right _ _).trans (min_le_right _ _)
  let U := ball t₀ d
  let K := window a b ∩ closedBall t₀ d
  have htK : t₀ ∈ K := ⟨htW, mem_closedBall_self hd.le⟩
  have htU : t₀ ∈ U := mem_ball_self hd
  have hU : MapsTo q K (chartAt H p).source := by
    intro t ht
    exact hqd₀ ⟨ht.1, closedBall_subset_closedBall (min_le_left _ _) ht.2⟩
  have htime : U ⊆ Ioo a b := by
    intro t ht
    have ht' := Metric.mem_ball.mp ht
    rw [Real.dist_eq, abs_lt] at ht'
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  obtain ⟨ψ, hψsupp, _, hψ, hψ01, hψone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (show U ∈ 𝓝 t₀ from ball_mem_nhds _ hd)
  let β := fun t => ψ t * g t
  have hg : ContDiffOn ℝ ∞ g K := chartResidual_smooth p q m V a b w hab hV hS hq inter_subset_left hU
  have hβ : ContDiffOn ℝ ∞ β K := hψ.contDiffOn.mul hg
  have hβsupp : tsupport β ⊆ U := by
    apply Subset.trans (closure_mono _ : closure (Function.support β) ⊆ closure (Function.support ψ)) hψsupp
    intro t ht
    by_contra hn
    have he : ψ t = 0 := Function.notMem_support.mp hn
    exact (Function.mem_support.mp ht) (by simp [β, he])
  let G := patchedVariation p q U β w
  obtain ⟨r, hr, hG, hmaps, hbase, hfixed, hfield⟩ :=
    exists_actual_constraint_chart_variation p q a b t₀ d β w hS hq hU hβ hβsupp htime
  have hD0 := hstat r G hr hG hmaps hbase hfixed
  have hD := actual_particle_nonaffine_variational_identity m V G r a b hr hab hV hG hfixed
  have hzero := neg_eq_zero.mp (hD.unique hD0)
  let F := fun t => R t (parameterField G r a b (0,t))
  have hReplace (t : ℝ) (ht : t ∈ window a b) :
      F t = ψ t * (g t)^2 := by
    change R t (parameterField (patchedVariation p q (ball t₀ d) β w) r a b (0,t)) = _
    rw [hfield t ht]
    by_cases ht' : t ∈ ball t₀ d
    · rw [if_pos ht']
      simp only [map_smul, smul_eq_mul]
      change (ψ t * g t) * g t = ψ t * (g t)^2
      ring
    · have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport (fun hψt => ht' (hψsupp hψt))
      simp [ht', h0]
  have hInt : (∫ t in a..b, F t) = 0 := by
    calc
      _ = (∫ t in a..b, particleNewtonResidual m V (fun s => G (0,s)) a b t
          (parameterField G r a b (0,t))) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        have h := actual_residual_eqOn (m := m) (V := V) hbase ht
        change R t (parameterField G r a b (0,t)) =
          particleNewtonResidual m V (fun s => G (0,s)) a b t (parameterField G r a b (0,t))
        rw [h]
      _ = 0 := hzero
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hR := actual_residual_smooth (m := m) hab hV (constraint_curve_ambient_smooth hS hq)
  have hF : ContinuousOn F (window a b) :=
    hR.continuousOn.clm_apply (family_slice_smooth (family_jet_smooth hr hab hG).1 h0).continuousOn
  by_contra hn
  have hpos := intervalIntegral.integral_pos (f := F) hab hF
    (fun t ht => by
      rw [hReplace t (Ioc_subset_Icc_self ht)]
      exact mul_nonneg (hψ01 (mem_range_self t)).1 (sq_nonneg _))
    ⟨t₀, htW, by
      rw [hReplace t₀ htW, hψone, one_mul]
      exact sq_pos_of_ne_zero hn⟩
  rw [hInt] at hpos
  exact (lt_irrefl 0) hpos

theorem actual_constrained_stationarity_chart_residual_closed (p : S) (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (w : H) {t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ window a b) (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hstat : ActualConstrainedStationary S m V (fun t => (q t).val) a b)
    (hsource : q t₀ ∈ (chartAt H p).source) :
    chartResidual p q m V a b w t₀ = 0 := by
  obtain ⟨d, hd, hU⟩ := exists_constraint_chart_time_window p
    (hq.continuousOn t₀ ht₀) hsource
  let E := Ioo a b ∩ ball t₀ d
  let K := window a b ∩ closedBall t₀ d
  have htK : t₀ ∈ K := ⟨ht₀, mem_closedBall_self hd.le⟩
  have hEK : E ⊆ K := fun _ ht => ⟨Ioo_subset_Icc_self ht.1, ball_subset_closedBall ht.2⟩
  have hclose : t₀ ∈ closure E := by
    have hcl : t₀ ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    rw [mem_closure_iff_nhds] at hcl ⊢
    intro O hO
    obtain ⟨x, hx⟩ := hcl (O ∩ ball t₀ d) (Filter.inter_mem hO (ball_mem_nhds t₀ hd))
    exact ⟨x, hx.1.1, hx.2, hx.1.2⟩
  have hEq : EqOn (chartResidual p q m V a b w) (fun _ : ℝ => 0) E :=
    fun _ ht => actual_constrained_stationarity_chart_residual_interior
      p q m V a b w hab ht.1 hV hS hq hstat (hU (hEK ht))
  have hcont := (chartResidual_smooth p q m V a b w hab hV hS hq inter_subset_left hU).continuousOn
  have hsmall : E ∪ {t₀} ⊆ K := union_subset hEK (singleton_subset_iff.mpr htK)
  have hAll := hEq.of_subset_closure (hcont.mono hsmall) continuousOn_const subset_union_left
    (union_subset subset_closure (singleton_subset_iff.mpr hclose))
  exact hAll (Or.inr rfl)

/-- On the actual constrained configuration, the ambient Newton residual
has zero restriction to the genuine tangent subspace, including endpoints. -/
theorem actual_constrained_stationary_tangent_residual_zero (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ)
    (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hstat : ActualConstrainedStationary S m V (fun t => (q t).val) a b)
    (t : ℝ) (ht : t ∈ window a b) :
    (particleNewtonResidual m V (fun s => (q s).val) a b t).comp (tangentInclusion (H := H) (q t)) = 0 := by
  ext z
  let p := q t
  have hx : q t ∈ (chartAt H p).source := mem_chart_source H p
  have hw' : tangentInclusion (H := H) (q t) z ∈ Set.range (fderiv ℝ (chartInclusion p) (chartAt H p (q t))) := by
    rw [chart_inclusion_actual_tangent_range p (q t) hS hx]
    exact ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hw'
  change particleNewtonResidual m V (fun s => (q s).val) a b t (tangentInclusion (H := H) (q t) z) = 0
  rw [← hw]
  exact actual_constrained_stationarity_chart_residual_closed p q m V a b w hab ht hV hS hq hstat hx

#print axioms actual_constrained_stationarity_chart_residual_interior
#print axioms actual_constrained_stationarity_chart_residual_closed
#print axioms actual_constrained_stationary_tangent_residual_zero

end CannasHarness.Ch19ActualConstraint
