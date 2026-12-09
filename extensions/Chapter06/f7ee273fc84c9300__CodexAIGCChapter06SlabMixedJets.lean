import CannasHarness.CodexAIGCChapter06DirectionalTimeJets

/-!
# Pure normal jets determine the full seam jets of a smooth slab

The tangential part of each next derivative is obtained by
differentiating its equality as a function on the entire spatial
slice. The time part is the next normal derivative. Real within
Schwarz symmetry identifies these with the pure normal jets of
the actual derivative field, so induction recovers all mixed jets.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch06SlabMixedJets

open Ch06DirectionalTimeJets

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev slab (E : Type u) (T : Set ℝ) : Set (ℝ × E) := T ×ˢ Set.univ

abbrev timeVector (E : Type u) [Zero E] : ℝ × E := (1,0)

section Calc

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Within differentiation in a spatial direction of a fixed-time
slice agrees with differentiating the actual unrestricted slice. -/
theorem directionalWithin_spatial_slice {T : Set ℝ} {c : ℝ} (hc : c ∈ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) (x v : E) :
    directionalWithin (slab E T) (0,v) f (c,x) =
      fderiv ℝ (fun y : E => f (c,y)) x v := by
  have hu : (c,x) ∈ slab E T := ⟨hc,mem_univ _⟩
  have hF := ((hf.differentiableOn (by simp)) (c,x) hu).hasFDerivWithinAt
  have hn : ∀ᶠ y : E in 𝓝 x, (c,y) ∈ slab E T :=
    Filter.Eventually.of_forall (fun y => ⟨hc,mem_univ y⟩)
  have hX := hF.comp_hasFDerivAt x (hasFDerivAt_prodMk_right c x) hn
  exact (congrArg (fun D : E →L[ℝ] F => D v) hX.fderiv).symm

private theorem split_direction {T : Set ℝ} {c : ℝ} (hc : c ∈ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) (x : E) (v : ℝ × E) :
    directionalWithin (slab E T) v f (c,x) =
      v.1 • directionalWithin (slab E T) (timeVector E) f (c,x) +
        fderiv ℝ (fun y : E => f (c,y)) x v.2 := by
  have he : v = v.1 • timeVector E + (0,v.2) := by
    ext <;> simp [timeVector]
  have hs := directionalWithin_spatial_slice hc hf x v.2
  rw [← hs]
  change fderivWithin ℝ f (slab E T) (c,x) v =
    v.1 • fderivWithin ℝ f (slab E T) (c,x) (timeVector E) +
      fderivWithin ℝ f (slab E T) (c,x) (0,v.2)
  exact (congrArg (fun w => fderivWithin ℝ f (slab E T) (c,x) w) he).trans
    (by rw [map_add,map_smul])

private theorem derivative_normal_eq_directional {T : Set ℝ} {c : ℝ} (hc : c ∈ T)
    (hs : UniqueDiffOn ℝ (slab E T))
    (hi : slab E T ⊆ closure (interior (slab E T)))
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) (n : ℕ) (x : E) (v : ℝ × E) :
    repeatedWithin (slab E T) (timeVector E) n (fderivWithin ℝ f (slab E T)) (c,x) v =
      directionalWithin (slab E T) v (repeatedWithin (slab E T) (timeVector E) n f) (c,x) := by
  let D := fderivWithin ℝ f (slab E T)
  let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hD : ContDiffOn ℝ ∞ D (slab E T) := hf.fderivWithin hs (by simp)
  have hP := repeatedWithin_postcomp hs hD L (timeVector E) n
  have hp := hP (show (c,x) ∈ slab E T from ⟨hc,mem_univ _⟩)
  have hC := repeatedWithin_directionalWithin hs hi hf (timeVector E) v n
  exact hp.symm.trans (hC (show (c,x) ∈ slab E T from ⟨hc,mem_univ _⟩))

/-- If all the original time traces match on a seam, the same is
true for all the time traces of the full derivative fields. This
retains the original tangential derivative rather than choosing
one arbitrarily. -/
theorem derivativeField_normal_jets_match {S T : Set ℝ} {c : ℝ}
    (hcS : c ∈ S) (hcT : c ∈ T)
    (hs : UniqueDiffOn ℝ (slab E S)) (ht : UniqueDiffOn ℝ (slab E T))
    (hiS : slab E S ⊆ closure (interior (slab E S)))
    (hiT : slab E T ⊆ closure (interior (slab E T)))
    {f g : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (slab E S)) (hg : ContDiffOn ℝ ∞ g (slab E T))
    (h : ∀ n x, repeatedWithin (slab E S) (timeVector E) n f (c,x) =
      repeatedWithin (slab E T) (timeVector E) n g (c,x)) (n : ℕ) (x : E) :
    repeatedWithin (slab E S) (timeVector E) n (fderivWithin ℝ f (slab E S)) (c,x) =
      repeatedWithin (slab E T) (timeVector E) n (fderivWithin ℝ g (slab E T)) (c,x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_normal_eq_directional hcS hs hiS hf,derivative_normal_eq_directional hcT ht hiT hg]
  rw [split_direction hcS (repeatedWithin_smooth hs hf (timeVector E) n),
    split_direction hcT (repeatedWithin_smooth ht hg (timeVector E) n)]
  have hn := h (n+1) x
  rw [repeatedWithin_succ,repeatedWithin_succ] at hn
  rw [hn]
  have hq : (fun y : E => repeatedWithin (slab E S) (timeVector E) n f (c,y)) =
      fun y : E => repeatedWithin (slab E T) (timeVector E) n g (c,y) := funext (h n)
  rw [hq]

end Calc

/-- Complete equality of the genuine within Taylor towers follows
from matching the normal time jets over the actual whole seam. -/
theorem slab_iteratedFDerivWithin_match_of_normal {S T : Set ℝ} {c : ℝ}
    (hcS : c ∈ S) (hcT : c ∈ T)
    (hs : UniqueDiffOn ℝ (slab E S)) (ht : UniqueDiffOn ℝ (slab E T))
    (hiS : slab E S ⊆ closure (interior (slab E S)))
    (hiT : slab E T ⊆ closure (interior (slab E T))) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × E → F},
      ContDiffOn ℝ ∞ f (slab E S) → ContDiffOn ℝ ∞ g (slab E T) →
      (∀ k x, repeatedWithin (slab E S) (timeVector E) k f (c,x) =
        repeatedWithin (slab E T) (timeVector E) k g (c,x)) →
      ∀ x, iteratedFDerivWithin ℝ n f (slab E S) (c,x) =
        iteratedFDerivWithin ℝ n g (slab E T) (c,x) := by
  induction n with
  | zero =>
    intro F _ _ f g hf hg h x
    ext m
    simpa only [iteratedFDerivWithin_zero_apply,repeatedWithin_zero] using h 0 x
  | succ n ih =>
    intro F _ _ f g hf hg h x
    have hadf : ContDiffOn ℝ ∞ (fderivWithin ℝ f (slab E S)) (slab E S) :=
      hf.fderivWithin hs (by simp)
    have hadg : ContDiffOn ℝ ∞ (fderivWithin ℝ g (slab E T)) (slab E T) :=
      hg.fderivWithin ht (by simp)
    have hm := ih hadf hadg (derivativeField_normal_jets_match hcS hcT hs ht hiS hiT hf hg h) x
    rw [iteratedFDerivWithin_succ_eq_comp_right hs (show (c,x) ∈ slab E S from ⟨hcS,mem_univ _⟩),
      iteratedFDerivWithin_succ_eq_comp_right ht (show (c,x) ∈ slab E T from ⟨hcT,mem_univ _⟩)]
    exact congrArg _ hm

end CannasHarness.Smooth.Ch06SlabMixedJets
