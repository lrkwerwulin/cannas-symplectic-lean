import CannasHarness.CodexAIGCChapter06EndpointJetRealization
import CannasHarness.CodexAIGCChapter06SlabEndpointJets
import CannasHarness.CodexAIGCChapter06ClosedTaylorGlue
import Mathlib.Tactic.Linarith

/-!
# A genuine extension of a smooth field on a closed time interval

The Euclidean local ingredient for Gray 10.5's outstanding native
section extension. A fixed compact spatial support suffices to extend
a C∞ function from [0,1] × E to all real times, without any flatness or
extension premise on either boundary. It is proved by actual Borel
endpoint jets and closed-set Taylor gluing; no normal derivatives are
discarded or time-reparametrized.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch06EuclideanClosedTimeExtension

open Ch06DirectionalTimeJets Ch06SlabMixedJets Ch06SlabEndpointJets
  Ch06EndpointJetRealization Ch06ClosedTaylorGlue

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev T : Set ℝ := Icc 0 1
private abbrev S : Set (ℝ × E) := slab E T
private abbrev L : Set (ℝ × E) := slab E (Iic 0)
private abbrev R : Set (ℝ × E) := slab E (Ici 1)

omit [NormedSpace ℝ E] in
private theorem slab_thick :
    S (E := E) ⊆ closure (interior (S (E := E))) := by
  simp only [S, slab, interior_prod_eq, interior_Icc, interior_univ,
    closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1), closure_univ]
  exact Subset.rfl

omit [NormedSpace ℝ E] in
private theorem left_thick :
    L (E := E) ⊆ closure (interior (L (E := E))) := by
  simp only [L, slab, interior_prod_eq, interior_Iic, interior_univ,
    closure_prod_eq, closure_Iio, closure_univ]
  exact Subset.rfl

omit [NormedSpace ℝ E] in
private theorem right_thick :
    R (E := E) ⊆ closure (interior (R (E := E))) := by
  simp only [R, slab, interior_prod_eq, interior_Ici, interior_univ,
    closure_prod_eq, closure_Ioi, closure_univ]
  exact Subset.rfl

/-- The unchanged function in the middle, with separate endpoint
extensions on the two original exterior half-lines. -/
def splice (f left right : ℝ × E → F) (z : ℝ × E) : F :=
  if z.1 < 0 then left z else if 1 < z.1 then right z else f z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem splice_eq_on (f left right : ℝ × E → F) :
    EqOn (splice f left right) f (S (E := E)) := by
  intro z hz
  simp only [splice, if_neg (not_lt_of_ge hz.1.1),
    if_neg (not_lt_of_ge hz.1.2)]

/-- Full C∞ gluing follows from the actual normal traces along each
whole spatial boundary, using the existing within mixed-jet theorem. -/
theorem splice_smooth (f left right : ℝ × E → F)
    (hf : ContDiffOn ℝ ∞ f (S (E := E)))
    (hl : ContDiff ℝ ∞ left) (hr : ContDiff ℝ ∞ right)
    (hleft : ∀ n x,
      repeatedWithin (S (E := E)) (timeVector E) n f (0, x) =
        repeatedWithin (L (E := E)) (timeVector E) n left (0, x))
    (hright : ∀ n x,
      repeatedWithin (S (E := E)) (timeVector E) n f (1, x) =
        repeatedWithin (R (E := E)) (timeVector E) n right (1, x)) :
    ContDiff ℝ ∞ (splice f left right) := by
  classical
  have hs : IsClosed (S (E := E)) := isClosed_Icc.prod isClosed_univ
  have hls : IsClosed (L (E := E)) := isClosed_Iic.prod isClosed_univ
  have hrs : IsClosed (R (E := E)) := isClosed_Ici.prod isClosed_univ
  have hud : UniqueDiffOn ℝ (S (E := E)) :=
    uniqueDiffOn_slab (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
  have hld : UniqueDiffOn ℝ (L (E := E)) :=
    uniqueDiffOn_slab (uniqueDiffOn_Iic 0)
  have hrd : UniqueDiffOn ℝ (R (E := E)) :=
    uniqueDiffOn_slab (uniqueDiffOn_Ici 1)
  have hjetl : ∀ z ∈ S (E := E) ∩ L (E := E), ∀ n,
      iteratedFDerivWithin ℝ n f (S (E := E)) z =
        iteratedFDerivWithin ℝ n left (L (E := E)) z := by
    rintro ⟨t, x⟩ hz n
    have he : t = 0 := le_antisymm hz.2.1 hz.1.1.1
    subst t
    exact slab_iteratedFDerivWithin_match_of_normal
      (show (0 : ℝ) ∈ T from ⟨le_rfl, zero_le_one⟩)
      (show (0 : ℝ) ∈ Iic (0 : ℝ) by simp)
      hud hld slab_thick left_thick n hf hl.contDiffOn hleft x
  have hjetr : ∀ z ∈ S (E := E) ∩ R (E := E), ∀ n,
      iteratedFDerivWithin ℝ n f (S (E := E)) z =
        iteratedFDerivWithin ℝ n right (R (E := E)) z := by
    rintro ⟨t, x⟩ hz n
    have he : t = 1 := le_antisymm hz.1.1.2 hz.2.1
    subst t
    exact slab_iteratedFDerivWithin_match_of_normal
      (show (1 : ℝ) ∈ T from ⟨zero_le_one, le_rfl⟩)
      (show (1 : ℝ) ∈ Ici (1 : ℝ) by simp)
      hud hrd slab_thick right_thick n hf hr.contDiffOn hright x
  have huel : S (E := E) ∪ L (E := E) = slab E (Iic 1) := by
    ext z
    simp only [S, L, slab, mem_union, mem_prod, mem_Icc, mem_Iic, mem_univ,
      and_true]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.trans zero_le_one
    · intro h
      by_cases h₀ : 0 ≤ z.1
      · exact Or.inl ⟨h₀, h⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h₀))
  have huer : S (E := E) ∪ R (E := E) = slab E (Ici 0) := by
    ext z
    simp only [S, R, slab, mem_union, mem_prod, mem_Icc, mem_Ici, mem_univ,
      and_true]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact zero_le_one.trans h
    · intro h
      by_cases h₁ : z.1 ≤ 1
      · exact Or.inl ⟨h, h₁⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h₁))
  have hlglue := contDiffOn_piecewise_of_closed_jet_agreement
    hs hls hud hld f left hf hl.contDiffOn hjetl
  have hrglue := contDiffOn_piecewise_of_closed_jet_agreement
    hs hrs hud hrd f right hf hr.contDiffOn hjetr
  rw [huel] at hlglue
  rw [huer] at hrglue
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h₁ : z.1 < 1
  · have hn : slab E (Iic 1) ∈ 𝓝 z := Filter.mem_of_superset
      ((isOpen_Iio.preimage continuous_fst).mem_nhds h₁)
      (fun q hq => ⟨mem_Iic.mpr (le_of_lt hq), mem_univ q.2⟩)
    apply (hlglue.contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds h₁] with q hq
    change q.1 < 1 at hq
    by_cases h₀ : q.1 < 0
    · have hqS : q ∉ S (E := E) := fun h => (not_lt_of_ge h.1.1) h₀
      simp [splice, h₀, hqS]
    · have hqS : q ∈ S (E := E) := ⟨⟨le_of_not_gt h₀, hq.le⟩, mem_univ _⟩
      simp [splice, h₀, not_lt_of_ge hq.le, hqS]
  · have h₀ : 0 < z.1 := lt_of_lt_of_le zero_lt_one (le_of_not_gt h₁)
    have hn : slab E (Ici 0) ∈ 𝓝 z := Filter.mem_of_superset
      ((isOpen_Ioi.preimage continuous_fst).mem_nhds h₀)
      (fun q hq => ⟨mem_Ici.mpr (le_of_lt hq), mem_univ q.2⟩)
    apply (hrglue.contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds h₀] with q hq
    change 0 < q.1 at hq
    have hqneg : ¬q.1 < 0 := not_lt_of_ge hq.le
    by_cases hq₁ : 1 < q.1
    · have hqS : q ∉ S (E := E) := fun h => (not_lt_of_ge h.1.2) hq₁
      simp [splice, hqneg, hq₁, hqS]
    · have hqS : q ∈ S (E := E) := ⟨⟨hq.le, le_of_not_gt hq₁⟩, mem_univ _⟩
      simp [splice, hqneg, hq₁, hqS]

/-- A full local extension theorem: the original time coordinate and
all endpoint jets are retained, and the same spatial support remains. -/
theorem exists_smooth_extension_of_compact_spatial_support [CompleteSpace F]
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f (S (E := E)))
    (K : Set E) (hK : IsCompact K)
    (hzero : ∀ t ∈ T, ∀ x ∉ K, f (t, x) = 0) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧
      EqOn g f (S (E := E)) ∧
      ∀ (t : ℝ) (x : E), x ∉ K → g (t, x) = 0 := by
  let j₀ (n : ℕ) (x : E) :=
    repeatedWithin (S (E := E)) (timeVector E) n f (0, x)
  let j₁ (n : ℕ) (x : E) :=
    repeatedWithin (S (E := E)) (timeVector E) n f (1, x)
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc zero_lt_one
  have h₀ : (0 : ℝ) ∈ T := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ T := ⟨zero_le_one, le_rfl⟩
  obtain ⟨left, hl, hlj, hlzero⟩ := exists_smooth_with_prescribed_time_jets j₀
    (fun n => timeEndpointJet_smooth hT hf h₀ n)
    (fun n => timeEndpointJet_hasCompactSupport hT hf h₀ hK hzero n)
  obtain ⟨right₀, hr₀, hrj, hrzero⟩ := exists_smooth_with_prescribed_time_jets j₁
    (fun n => timeEndpointJet_smooth hT hf h₁ n)
    (fun n => timeEndpointJet_hasCompactSupport hT hf h₁ hK hzero n)
  let right (z : ℝ × E) := right₀ (z.1 - 1, z.2)
  have hr : ContDiff ℝ ∞ right :=
    hr₀.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hleft : ∀ n x,
      repeatedWithin (S (E := E)) (timeVector E) n f (0, x) =
        repeatedWithin (L (E := E)) (timeVector E) n left (0, x) := by
    intro n x
    symm
    exact (smooth_normal_jet_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hl (by simp) n x).trans
      (hlj n x)
  have hright : ∀ n x,
      repeatedWithin (S (E := E)) (timeVector E) n f (1, x) =
        repeatedWithin (R (E := E)) (timeVector E) n right (1, x) := by
    intro n x
    symm
    apply (smooth_normal_jet_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hr (by simp) n x).trans
    change iteratedDeriv n (fun t : ℝ => right₀ (t - 1, x)) 1 = j₁ n x
    have hshift := congrFun
      (iteratedDeriv_comp_sub_const n (fun t : ℝ => right₀ (t, x)) 1) (1 : ℝ)
    simp only [sub_self] at hshift
    exact hshift.trans (hrj n x)
  refine ⟨splice f left right, splice_smooth f left right hf hl hr hleft hright,
    splice_eq_on f left right, ?_⟩
  intro t x hx
  have hlz : left (t, x) = 0 := hlzero (t, x)
    (fun n => timeEndpointJet_zero_off_support hT hf h₀ hzero n x hx)
  have hrz : right (t, x) = 0 := hrzero (t - 1, x)
    (fun n => timeEndpointJet_zero_off_support hT hf h₁ hzero n x hx)
  by_cases ht₀ : t < 0
  · simpa only [splice, if_pos ht₀] using hlz
  · by_cases ht₁ : 1 < t
    · simpa only [splice, if_neg ht₀, if_pos ht₁] using hrz
    · simpa only [splice, if_neg ht₀, if_neg ht₁] using
        hzero t ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩ x hx

end CannasHarness.Smooth.Ch06EuclideanClosedTimeExtension
