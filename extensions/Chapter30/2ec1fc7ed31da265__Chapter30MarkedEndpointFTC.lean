import CannasHarness.Chapter30MarkedEndpointMeshCut
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Elementary variable-endpoint fundamental theorem for the
actual normalized common meshes. Exact rational cuts, continuity
of both endpoints, and reversal give additivity, then a genuine
Banach-valued within derivative at all clocks (including endpoints). -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "I" => (Icc (0 : ℝ) 1)

private def rationalOpenUnit : Set ℝ :=
  {t | ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ (q:ℝ) = t}

private theorem rationalOpenUnit_subset : rationalOpenUnit ⊆ I := by
  rintro t ⟨q,hq₀,hq₁,rfl⟩
  exact ⟨hq₀.le,hq₁.le⟩

private theorem unit_subset_closure_rationalOpenUnit : I ⊆ closure rationalOpenUnit := by
  intro t ht
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h : max 0 (t-ε) < min 1 (t+ε) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨zero_lt_one,by linarith only [ht.1,hε]⟩,
      ⟨by linarith only [ht.2,hε],by linarith only [hε]⟩⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hl := (max_lt_iff.1 hq)
  have hr := (lt_min_iff.1 hq')
  refine ⟨(q:ℝ),⟨q,hl.1,hr.1,rfl⟩,?_⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hr.2],by linarith only [hl.2]⟩

private theorem exists_nat_grid_of_rat {q : ℚ} (h₀ : 0 < (q:ℝ)) (h₁ : (q:ℝ) < 1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ meshPoint (m+n) m = (q:ℝ) := by
  have hq : 0 < q := by exact_mod_cast h₀
  have hNum : 0 < q.num := Rat.num_pos.2 hq
  let m := q.num.toNat
  have hmCast : (m : ℤ) = q.num := Int.toNat_of_nonneg hNum.le
  have hm : 0 < m := by omega
  have hden : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hCast : (q:ℝ) = (m:ℝ)/(q.den:ℝ) := by
    rw [Rat.cast_def,← hmCast,Int.cast_natCast]
  have hLt : m < q.den := by
    rw [hCast,div_lt_one hden] at h₁
    exact_mod_cast h₁
  let n := q.den-m
  have hn : 0 < n := by omega
  have hSum : m+n = q.den := by omega
  exact ⟨m,n,hm,hn,by rw [meshPoint,hSum,← hCast]⟩

theorem marked_endpoint_cut_clock {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a c : ℝ} (ha : a ∈ s) (hc : c ∈ s)
    {u : ℝ} (hu : u ∈ I) :
    let b := markedClockBetween a c u
    markedEndpointIntegral f a c = markedEndpointIntegral f a b + markedEndpointIntegral f b c := by
  let m := markedClockBetween a c
  let J := markedEndpointIntegral f
  have hm : Continuous m := by
    unfold m markedClockBetween
    fun_prop
  have hmap : MapsTo m I s := markedClockBetween_mapsTo hs ha hc
  have hJ := marked_endpoint_integral_continuousOn hK hs hf
  have hL : ContinuousOn (fun t => J a (m t)) I :=
    hJ.comp (continuous_const.prodMk hm).continuousOn (fun t ht => ⟨ha,hmap ht⟩)
  have hR : ContinuousOn (fun t => J (m t) c) I :=
    hJ.comp (hm.prodMk continuous_const).continuousOn (fun t ht => ⟨hmap ht,hc⟩)
  let C := {t ∈ I | J a c = J a (m t) + J (m t) c}
  have hC : IsClosed C := isClosed_Icc.isClosed_eq continuousOn_const (hL.add hR)
  have hRational : rationalOpenUnit ⊆ C := by
    intro t ht
    obtain ⟨q,ht₀,ht₁,rfl⟩ := ht
    obtain ⟨M,N,hM,hN,hq⟩ := exists_nat_grid_of_rat ht₀ ht₁
    refine ⟨⟨ht₀.le,ht₁.le⟩,?_⟩
    have H := marked_endpoint_cut_nat hK hs hf ha hc hM hN
    dsimp only at H
    rw [hq] at H
    exact H
  exact ((closure_minimal hRational hC) (unit_subset_closure_rationalOpenUnit hu)).2

theorem marked_endpoint_cut_between {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a b c : ℝ} (ha : a ∈ s) (hc : c ∈ s)
    (hb : b ∈ uIcc a c) :
    markedEndpointIntegral f a c = markedEndpointIntegral f a b + markedEndpointIntegral f b c := by
  rw [← segment_eq_uIcc,segment_eq_image_lineMap] at hb
  obtain ⟨t,ht,rfl⟩ := hb
  have h : markedClockBetween a c t = AffineMap.lineMap a c t := by
    rw [markedClockBetween,AffineMap.lineMap_apply_ring']
    ring
  simpa only [h] using marked_endpoint_cut_clock hK hs hf ha hc ht

private theorem between_three_reals (a b c : ℝ) :
    b ∈ uIcc a c ∨ a ∈ uIcc b c ∨ c ∈ uIcc a b := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact Or.inl (by rw [uIcc_of_le (hab.trans hbc)]; exact ⟨hab,hbc⟩)
    · rcases le_total a c with hac|hca
      · exact Or.inr (Or.inr (by rw [uIcc_of_le hab]; exact ⟨hac,hcb⟩))
      · exact Or.inr (Or.inl (by rw [uIcc_of_ge hcb]; exact ⟨hca,hab⟩))
  · rcases le_total c b with hcb|hbc
    · exact Or.inl (by rw [uIcc_of_ge (hcb.trans hba)]; exact ⟨hcb,hba⟩)
    · rcases le_total a c with hac|hca
      · exact Or.inr (Or.inl (by rw [uIcc_of_le hbc]; exact ⟨hba,hac⟩))
      · exact Or.inr (Or.inr (by rw [uIcc_of_ge hba]; exact ⟨hbc,hca⟩))

theorem marked_endpoint_integral_add {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a b c : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    markedEndpointIntegral f a c = markedEndpointIntegral f a b + markedEndpointIntegral f b c := by
  let J := markedEndpointIntegral f
  change J a c = J a b + J b c
  rcases between_three_reals a b c with H|H|H
  · exact marked_endpoint_cut_between hK hs hf ha hc H
  · have hCut : J b c = J b a + J a c := marked_endpoint_cut_between hK hs hf hb hc H
    have hRev : J b a = -J a b := marked_endpoint_integral_reverse hK hs hf ha hb
    rw [hCut,hRev]
    abel
  · have hCut : J a b = J a c + J c b := marked_endpoint_cut_between hK hs hf ha hb H
    have hRev : J c b = -J b c := marked_endpoint_integral_reverse hK hs hf hb hc
    rw [hCut,hRev]
    abel

/-- Genuine FTC for every continuous real-Banach-valued path on a
compact convex set, without assuming a differentiable primitive. -/
theorem marked_endpoint_integral_hasDerivWithinAt {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) :
    HasDerivWithinAt (markedEndpointIntegral f a) (f t) s t := by
  let j : ℝ → ℝ × ℝ := fun y => (t,y)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hMap : MapsTo j s (s ×ˢ s) := fun y hy => ⟨ht,hy⟩
  have hM : ContinuousOn (fun q : ℝ × ℝ => markedEndpointMean f q.1 q.2) (s ×ˢ s) :=
    marked_endpoint_mean_continuousOn hK hs hf
  have hcont := hM.comp hj.continuousOn hMap
  change ContinuousOn (markedEndpointMean f t) s at hcont
  have hlim : Tendsto (markedEndpointMean f t) (𝓝[s \ {t}] t) (𝓝 (f t)) := by
    rw [← marked_endpoint_mean_diagonal f t]
    exact (hcont t ht).mono sdiff_subset
  have hSame : markedEndpointMean f t =ᶠ[𝓝[s \ {t}] t] slope (markedEndpointIntegral f a) t := by
    have hmem : ∀ᶠ y in 𝓝[s \ {t}] t, y ∈ s \ {t} := self_mem_nhdsWithin
    filter_upwards [hmem] with y hy
    have hyne : y ≠ t := fun he => hy.2 (Set.mem_singleton_iff.2 he)
    have hΔ : markedEndpointIntegral f a y - markedEndpointIntegral f a t =
        markedEndpointIntegral f t y := by
      rw [marked_endpoint_integral_add hK hs hf ha ht hy.1,add_comm,add_sub_cancel_right]
    rw [slope_def_module,hΔ,markedEndpointIntegral,inv_smul_smul₀ (sub_ne_zero.2 hyne)]
  exact hasDerivWithinAt_iff_tendsto_slope.2 (hlim.congr' hSame)

/-- A supplied primitive, when there is one, has the actual
endpoint difference given by the newly constructed integral. -/
theorem marked_endpoint_integral_eq_sub_of_hasDerivWithinAt {s : Set ℝ}
    (hK : IsCompact s) (hs : Convex ℝ s) {f γ : ℝ → E}
    (hf : ContinuousOn f s) (hγ : ∀ t ∈ s, HasDerivWithinAt γ (f t) s t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    markedEndpointIntegral f a b = γ b - γ a := by
  let g := fun t => γ t - markedEndpointIntegral f a t
  have hg (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt g 0 s t := by
    change HasDerivWithinAt (γ - markedEndpointIntegral f a) 0 s t
    have h := (hγ t ht).sub (marked_endpoint_integral_hasDerivWithinAt hK hs hf ha ht)
    rw [sub_self] at h
    exact h
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0:E))
    hg (C := 0) (fun _ _ => by simp) hs ha hb
  have hSame : g b = g a := sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa only [zero_mul] using hd))
  change γ b - markedEndpointIntegral f a b = γ a - markedEndpointIntegral f a a at hSame
  rw [marked_endpoint_integral_self,sub_zero] at hSame
  calc
    _ = γ b - (γ b - markedEndpointIntegral f a b) := by abel
    _ = _ := by rw [hSame]

end Cannas.ActualCoisotropicAffine
