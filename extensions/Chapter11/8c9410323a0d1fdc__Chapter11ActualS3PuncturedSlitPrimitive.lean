import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Concrete slit stars for the actual punctured three-coordinate overlap.
Their connected intersection allows true scalar primitives to glue.
The analytic construction of the two local primitives is not assumed as a theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3Slit
open Set Filter
open scoped ContDiff Topology

abbrev V := Fin 3 → ℝ
abbrev Cov := V →L[ℝ] ℝ

def transverseAway : Set V := {x | x 1 ≠ 0 ∨ x 2 ≠ 0}

def slitStar (s : ℝ) : Set V := {x | 0 < s*x 0 ∨ x ∈ transverseAway}

def slitCenter (s : ℝ) : V := ![s,0,0]

theorem transverseAway_open : IsOpen transverseAway :=
  (isClosed_singleton.isOpen_compl.preimage (continuous_apply 1)).union
    (isClosed_singleton.isOpen_compl.preimage (continuous_apply 2))

theorem actual_slit_star_open (s : ℝ) : IsOpen (slitStar s) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0))).union
    transverseAway_open

theorem actual_slit_center_mem {s : ℝ} (hs : s ≠ 0) : slitCenter s ∈ slitStar s :=
  Or.inl (mul_self_pos.mpr hs)

theorem actual_slit_starConvex {s : ℝ} (hs : s ≠ 0) :
    StarConvex ℝ (slitCenter s) (slitStar s) := by
  intro y hy a b ha hb hab
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    rw [hb0, ha1, one_smul, zero_smul, add_zero]
    exact actual_slit_center_mem hs
  have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases hy with h | h | h
  · left
    change 0 < s*(a*s+b*y 0)
    rw [show s*(a*s+b*y 0) = a*(s*s)+b*(s*y 0) by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg s)) (mul_pos hb' h)
  · exact Or.inr (Or.inl (by
      change a*0+b*y 1 ≠ 0
      rw [mul_zero, zero_add]
      exact mul_ne_zero hb0 h))
  · exact Or.inr (Or.inr (by
      change a*0+b*y 2 ≠ 0
      rw [mul_zero, zero_add]
      exact mul_ne_zero hb0 h))

theorem actual_star_slits_intersection :
    slitStar 1 ∩ slitStar (-1) = transverseAway := by
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h | h
    · rcases h₂ with h' | h'
      · change 0 < (1 : ℝ)*x 0 at h
        change 0 < (-1 : ℝ)*x 0 at h'
        linarith
      · exact h'
    · exact h
  · intro hx
    exact ⟨Or.inr hx, Or.inr hx⟩

theorem actual_star_slits_cover_puncture :
    slitStar 1 ∪ slitStar (-1) = ({0}ᶜ : Set V) := by
  ext x
  constructor
  · rintro (hx|hx) <;> rintro rfl
    · rcases hx with hx | (hx|hx) <;> simp at hx
    · rcases hx with hx | (hx|hx) <;> simp at hx
  · intro hx
    by_cases h₁ : x 1 = 0
    · by_cases h₂ : x 2 = 0
      · have h₀ : x 0 ≠ 0 := by
          intro h₀
          apply hx
          funext i
          fin_cases i <;> assumption
        rcases lt_or_gt_of_ne h₀ with hn | hp
        · exact Or.inr (Or.inl (by
            change 0 < (-1 : ℝ)*x 0
            linarith))
        · exact Or.inl (Or.inl (by simpa using hp))
      · exact Or.inl (Or.inr (Or.inr h₂))
    · exact Or.inl (Or.inr (Or.inl h₁))

def actualHalf (s : ℝ) (i : Fin 3) : Set V := {x | 0 < s*x i}

theorem actual_half_paths {s : ℝ} (hs : s ≠ 0) (i : Fin 3) : IsPathConnected (actualHalf s i) := by
  apply Convex.isPathConnected
  · let L : V →L[ℝ] ℝ := s • ContinuousLinearMap.proj i
    change Convex ℝ {x | 0 < L x}
    exact convex_halfSpace_gt L.toLinearMap.isLinear 0
  · exact ⟨fun _ => s, mul_self_pos.mpr hs⟩

theorem actual_slit_intersection_path_connected : IsPathConnected transverseAway := by
  let A := actualHalf 1 1
  let B := actualHalf 1 2
  let C := actualHalf (-1) 1
  let D := actualHalf (-1) 2
  have he : A ∪ B ∪ C ∪ D = transverseAway := by
    ext x
    change (((0 < 1*x 1 ∨ 0 < 1*x 2) ∨ 0 < (-1)*x 1) ∨ 0 < (-1)*x 2) ↔
      x 1 ≠ 0 ∨ x 2 ≠ 0
    simp only [one_mul, neg_one_mul, neg_pos]
    constructor
    · intro h
      rcases h with ((h|h)|h)|h
      · exact Or.inl h.ne.symm
      · exact Or.inr h.ne.symm
      · exact Or.inl h.ne
      · exact Or.inr h.ne
    · intro h
      rcases h with h|h
      · rcases lt_or_gt_of_ne h with h|h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inl h))
      · rcases lt_or_gt_of_ne h with h|h
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inr h))
  have hAB : (A ∩ B).Nonempty := by
    refine ⟨![0,1,1], ?_, ?_⟩ <;> change (0 : ℝ) < 1 * 1 <;> norm_num
  have hBC : ((A ∪ B) ∩ C).Nonempty := by
    refine ⟨![0,-1,1], Or.inr ?_, ?_⟩
    · change (0 : ℝ) < 1 * 1
      norm_num
    · change (0 : ℝ) < (-1) * (-1)
      norm_num
  have hCD : ((A ∪ B ∪ C) ∩ D).Nonempty := by
    refine ⟨![0,-1,-1], Or.inr ?_, ?_⟩ <;> change (0 : ℝ) < (-1) * (-1) <;> norm_num
  rw [← he]
  exact (((actual_half_paths one_ne_zero 1).union (actual_half_paths one_ne_zero 2) hAB).union
    (actual_half_paths (by norm_num : (-1 : ℝ) ≠ 0) 1) hBC).union
      (actual_half_paths (by norm_num : (-1 : ℝ) ≠ 0) 2) hCD

theorem actual_punctured_overlap_glue_local_primitive
    (A : V → Cov) (f g : V → ℝ)
    (hdf : ∀ x ∈ slitStar 1, HasFDerivAt f (A x) x)
    (hdg : ∀ x ∈ slitStar (-1), HasFDerivAt g (A x) x)
    (hf : ContDiffOn ℝ ∞ f (slitStar 1)) (hg : ContDiffOn ℝ ∞ g (slitStar (-1))) :
    ∃ F : V → ℝ, ContDiffOn ℝ ∞ F ({0}ᶜ : Set V) ∧
      ∀ x : V, x ≠ 0 → HasFDerivAt F (A x) x := by
  classical
  have hfD : DifferentiableOn ℝ f transverseAway := by
    intro x hx
    exact (hdf x (Or.inr hx)).differentiableAt.differentiableWithinAt
  have hgD : DifferentiableOn ℝ g transverseAway := by
    intro x hx
    exact (hdg x (Or.inr hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc⟩ := transverseAway_open.exists_eq_add_of_fderiv_eq
    actual_slit_intersection_path_connected.isConnected.isPreconnected hfD hgD (fun x hx =>
      (hdf x (Or.inr hx)).fderiv.trans (hdg x (Or.inr hx)).fderiv.symm)
  let F : V → ℝ := fun x => if x ∈ slitStar 1 then f x else g x+c
  have hleft : ∀ x ∈ slitStar 1, F =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [(actual_slit_star_open 1).mem_nhds hx] with y hy
    exact if_pos hy
  have hright : ∀ x ∈ slitStar (-1), F =ᶠ[𝓝 x] (fun y => g y+c) := by
    intro x hx
    filter_upwards [(actual_slit_star_open (-1)).mem_nhds hx] with y hy
    by_cases hy' : y ∈ slitStar 1
    · have hi : y ∈ transverseAway := by
        rw [← actual_star_slits_intersection]
        exact ⟨hy',hy⟩
      exact (if_pos hy').trans (hc hi)
    · exact if_neg hy'
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    rw [← actual_star_slits_cover_puncture] at hx
    rcases hx with hx|hx
    · exact ((hf.contDiffAt ((actual_slit_star_open 1).mem_nhds hx)).congr_of_eventuallyEq
        (hleft x hx)).contDiffWithinAt
    · exact (((hg.contDiffAt ((actual_slit_star_open (-1)).mem_nhds hx)).add
        contDiffAt_const).congr_of_eventuallyEq (hright x hx)).contDiffWithinAt
  · intro x hx
    have hx' : x ∈ slitStar 1 ∪ slitStar (-1) := by
      rwa [actual_star_slits_cover_puncture]
    rcases hx' with hx'|hx'
    · exact (hdf x hx').congr_of_eventuallyEq (hleft x hx')
    · exact ((hdg x hx').add_const c).congr_of_eventuallyEq (hright x hx')

#print axioms actual_slit_starConvex
#print axioms actual_star_slits_intersection
#print axioms actual_star_slits_cover_puncture
#print axioms actual_slit_intersection_path_connected
#print axioms actual_punctured_overlap_glue_local_primitive
end CannasHarness.Smooth.Ch11ActualS3Slit

