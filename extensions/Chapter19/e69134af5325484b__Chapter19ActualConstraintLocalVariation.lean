import CannasHarness.Chapter19ActualConstraintChartCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-! Construction of true fixed-endpoint families taking values in the
original constraint. The time cutoff is zero on a neighborhood of the
chart seam; a compact chart image supplies one positive parameter width. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section

open Set Filter Metric
open scoped ContDiff Manifold Topology Classical

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ, H) ∞ S]
local notation "IChart" => 𝓘(ℝ, H)
local notation "T" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, Config n)

def patchedVariation (p : S) (q : ℝ → S) (U : Set ℝ)
    (β : ℝ → ℝ) (w : H) (z : ℝ × ℝ) : Config n := by
  classical
  exact if z.2 ∈ U then chartInclusion p (chartAt H p (q z.2) + z.1 • (β z.2 • w))
    else (q z.2).val

private theorem compact_chart_perturbation_radius {K : Set ℝ} {O : Set H}
    {η u : ℝ → H} (hK : IsCompact K) (hO : IsOpen O)
    (hη : ContinuousOn η K) (hu : ContinuousOn u K) (hm : MapsTo η K O) :
    ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Icc (-r) r, ∀ t ∈ K, η t + e • u t ∈ O := by
  obtain ⟨δ, hδ, hball⟩ := (hK.image_of_continuousOn hη).exists_thickening_subset_open hO
    (image_subset_iff.mpr hm)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hu
  let B := max 1 B₀
  let r := δ / (2*B)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := div_pos hδ (by positivity)
  refine ⟨r, hr, ?_⟩
  intro e he t ht
  have he' : |e| ≤ r := abs_le.mpr he
  apply hball
  apply mem_thickening_iff.mpr
  refine ⟨η t, ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    |e| * ‖u t‖ ≤ r * B :=
      mul_le_mul he' ((hB₀ t ht).trans (le_max_right _ _)) (norm_nonneg _) hr.le
    _ = δ / 2 := by dsimp [r]; field_simp
    _ < δ := by linarith

private theorem parameterField_of_actual_column {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {G : ℝ × ℝ → A}
    {r a b t : ℝ} {u : A} (hr : 0 < r) (ht : t ∈ window a b)
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hu : HasDerivAt (fun e => G (e,t)) u 0) : parameterField G r a b (0,t) = u := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hs : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hr
  have hline : HasDerivAt (fun e : ℝ => (e,t)) eParam 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (x := (0:ℝ)) t)
  have hmaps : ∀ᶠ e : ℝ in 𝓝 0, (e,t) ∈ rectangle r a b := by
    filter_upwards [hs] with e he
    exact ⟨he, ht⟩
  have hd := ((hG.differentiableOn (by simp) (0,t) ⟨h0, ht⟩).hasFDerivWithinAt)
    |>.comp_hasDerivAt 0 hline hmaps
  exact hd.unique hu

/-- A compact, local γ-chart window and a smooth time cutoff supported
inside it produce an actual ambient smooth family whose paths all remain
in the original constraint set. The parameter derivative is proved, not
prescribed as an arbitrary admissible vector field. -/
theorem exists_actual_constraint_chart_variation (p : S) (q : ℝ → S)
    (a b t₀ d : ℝ) (β : ℝ → ℝ) (w : H)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hU : MapsTo q (window a b ∩ closedBall t₀ d) (chartAt H p).source)
    (hβ : ContDiffOn ℝ ∞ β (window a b ∩ closedBall t₀ d)) (hsupp : tsupport β ⊆ ball t₀ d)
    (htime : ball t₀ d ⊆ Ioo a b) :
    let G := patchedVariation p q (ball t₀ d) β w
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ G (rectangle r a b) ∧
      MapsTo G (rectangle r a b) S ∧
      EqOn (fun t => G (0,t)) (fun t => (q t).val) (window a b) ∧
      FixedEnds G r a b ∧
      (∀ t ∈ window a b,
        parameterField G r a b (0,t) =
          if t ∈ ball t₀ d then
            fderiv ℝ (chartInclusion p) (chartAt H p (q t)) (β t • w)
          else 0) := by
  classical
  let G := patchedVariation p q (ball t₀ d) β w
  let η := fun t : ℝ => chartAt H p (q t)
  let u := fun t : ℝ => β t • w
  let K := window a b ∩ closedBall t₀ d
  let U := ball t₀ d
  have hK : IsCompact K := isCompact_Icc.inter_right isClosed_closedBall
  have hη : ContDiffOn ℝ ∞ η K :=
    constraint_coordinate_path_smooth p (hq.mono inter_subset_left) hU
  have hu : ContDiffOn ℝ ∞ u K := hβ.smul contDiffOn_const
  have hm : MapsTo η K (chartAt H p).target := fun t ht => (chartAt H p).map_source (hU ht)
  obtain ⟨r, hr, hradius⟩ := compact_chart_perturbation_radius hK (chartAt H p).open_target
    hη.continuousOn hu.continuousOn hm
  let X := rectangle r a b
  let X₁ := X ∩ Prod.snd ⁻¹' U
  let X₀ := X ∩ Prod.snd ⁻¹' (tsupport β)ᶜ
  have hmk : MapsTo Prod.snd X₁ K := fun _ hz => ⟨hz.1.2, ball_subset_closedBall hz.2⟩
  have hch : ContDiffOn ℝ ∞ (chartInclusion p) (chartAt H p).target :=
    constraint_chart_inclusion_smooth p hS
  have hstep : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => η z.2 + z.1 • u z.2) X₁ :=
    (hη.comp contDiffOn_snd hmk).add (contDiffOn_fst.smul (hu.comp contDiffOn_snd hmk))
  have hG₁ : ContDiffOn ℝ ∞ G X₁ :=
    ((hch.comp hstep (fun z hz => hradius z.1 hz.1.1 z.2 (hmk hz))).congr fun z hz => by
      have hz' : z.2 ∈ ball t₀ d := hz.2
      simp [G, patchedVariation, hz', η, u])
  have hinv (t : ℝ) (ht : t ∈ K) : chartInclusion p (η t) = (q t).val :=
    congrArg Subtype.val ((chartAt H p).left_inv (hU ht))
  have hq₀ : ContDiffOn ℝ ∞ (fun t => (q t).val) (window a b) := constraint_curve_ambient_smooth hS hq
  have hG₀ : ContDiffOn ℝ ∞ G X₀ := by
    apply (hq₀.comp contDiffOn_snd (fun _ hz => hz.1.2)).congr
    intro z hz
    by_cases h : z.2 ∈ ball t₀ d
    · have hβz : β z.2 = 0 := image_eq_zero_of_notMem_tsupport hz.2
      simpa [G, patchedVariation, h, hβz, η] using hinv z.2 ⟨hz.1.2, ball_subset_closedBall h⟩
    · simp [G, patchedVariation, h]
  have hG : ContDiffOn ℝ ∞ G X := by
    intro z hz
    by_cases h : z.2 ∈ U
    · have hopen : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × ℝ)) := isOpen_ball.preimage continuous_snd
      exact (hG₁ z ⟨hz, h⟩).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds h)))
    · have hz' : z.2 ∈ (tsupport β)ᶜ := fun hmem => h (hsupp hmem)
      have hclosed : IsClosed (tsupport β) := isClosed_closure
      have hopen : IsOpen (Prod.snd ⁻¹' (tsupport β)ᶜ : Set (ℝ × ℝ)) :=
        hclosed.isOpen_compl.preimage continuous_snd
      exact (hG₀ z ⟨hz, hz'⟩).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz')))
  have hsub : MapsTo G X S := by
    intro z _
    by_cases h : z.2 ∈ ball t₀ d
    · simp [G, patchedVariation, h, chartInclusion]
    · simp [G, patchedVariation, h]
  have hbase : EqOn (fun t => G (0,t)) (fun t => (q t).val) (window a b) := by
    intro t ht
    by_cases h : t ∈ ball t₀ d
    · simpa [G, patchedVariation, h, η] using hinv t ⟨ht, ball_subset_closedBall h⟩
    · simp [G, patchedVariation, h]
  have hEnds : FixedEnds G r a b := by
    intro e _
    have ha : a ∉ ball t₀ d := fun h => lt_irrefl a (htime h).1
    have hb : b ∉ ball t₀ d := fun h => lt_irrefl b (htime h).2
    simp [G, patchedVariation, ha, hb]
  refine ⟨r, hr, hG, hsub, hbase, hEnds, ?_⟩
  intro t ht
  have ht0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  by_cases h : t ∈ ball t₀ d
  · simp only [if_pos h]
    have hpos : η t ∈ (chartAt H p).target := hm ⟨ht, ball_subset_closedBall h⟩
    have hd := (hch.contDiffAt ((chartAt H p).open_target.mem_nhds hpos)).differentiableAt (by simp)
    have hp : HasDerivAt (fun e : ℝ => η t + e • u t) (u t) 0 := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const (u t)).const_add (η t))
    have hval : η t + (0 : ℝ) • u t = η t := by simp
    apply parameterField_of_actual_column hr ht hG
    have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hval.symm
    simpa only [G, patchedVariation, h, if_pos, η, u, Function.comp_def] using hc
  · simp only [if_neg h]
    exact parameter_field_endpoint_eq_zero hr hG ht0 ht (fun e _ => by simp [patchedVariation, h])

#print axioms exists_actual_constraint_chart_variation

end CannasHarness.Ch19ActualConstraint
