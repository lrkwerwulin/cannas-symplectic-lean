import CannasHarness.CodexAIGCChapter06SlabMixedJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Actual smooth endpoint coefficients, with spatial support retained

The coefficients that enter the Borel construction are the true
repeated derivatives on the closed time domain. Each endpoint
coefficient is jointly determined by the original field, is a
smooth spatial function, and retains the original fixed compact
spatial support.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch06SlabEndpointJets

open Ch06DirectionalTimeJets Ch06SlabMixedJets

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniqueDiffOn_slab {T : Set ℝ} (hT : UniqueDiffOn ℝ T) :
    UniqueDiffOn ℝ (slab E T) :=
  hT.prod uniqueDiffOn_univ

private theorem directionalWithin_time_slice {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T))
    (x : E) {t : ℝ} (ht : t ∈ T) :
    directionalWithin (slab E T) (timeVector E) f (t,x) =
      derivWithin (fun r : ℝ => f (r,x)) T t := by
  have h := (hf.differentiableOn (by simp) (t,x) (show (t,x) ∈ slab E T from ⟨ht,mem_univ _⟩)).hasFDerivWithinAt
  have hto : MapsTo (fun r : ℝ => (r,x)) T (slab E T) :=
    fun _ hr => ⟨hr,mem_univ _⟩
  have hD := (h.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt hto).fderivWithin (hT t ht)
  exact (congrArg (fun D : ℝ →L[ℝ] F => D 1) hD).symm

/-- No open extension is assumed to define the jets on the seam. -/
theorem repeatedWithin_eq_iteratedDerivWithin_slice {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (slab E T)) (x : E) (n : ℕ) :
    EqOn (fun t : ℝ => repeatedWithin (slab E T) (timeVector E) n f (t,x))
      (fun t : ℝ => iteratedDerivWithin n (fun r : ℝ => f (r,x)) T t) T := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    change repeatedWithin (slab E T) (timeVector E) (n+1) f (t,x) = _
    rw [repeatedWithin_succ,iteratedDerivWithin_succ]
    rw [directionalWithin_time_slice hT
      (repeatedWithin_smooth (uniqueDiffOn_slab hT) hf (timeVector E) n) x ht]
    exact derivWithin_congr ih (ih ht)

theorem timeEndpointJet_smooth {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) {c : ℝ} (hc : c ∈ T) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : E =>
      repeatedWithin (slab E T) (timeVector E) n f (c,x)) := by
  have hl : ContDiff ℝ ∞ (fun x : E => (c,x)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp ((repeatedWithin_smooth (uniqueDiffOn_slab hT) hf
    (timeVector E) n).comp hl.contDiffOn fun x _ => ⟨hc,mem_univ x⟩)

theorem timeEndpointJet_zero_off_support {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) {c : ℝ} (hc : c ∈ T)
    {K : Set E} (hzero : ∀ t ∈ T, ∀ x ∉ K, f (t,x) = 0)
    (n : ℕ) (x : E) (hx : x ∉ K) :
    repeatedWithin (slab E T) (timeVector E) n f (c,x) = 0 := by
  have he : EqOn (fun t : ℝ => f (t,x)) (fun _ : ℝ => (0 : F)) T :=
    fun t ht => hzero t ht x hx
  exact (repeatedWithin_eq_iteratedDerivWithin_slice hT hf x n hc).trans
    ((iteratedDerivWithin_congr he hc).trans iteratedDerivWithin_fun_const_zero)

theorem timeEndpointJet_hasCompactSupport {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (slab E T)) {c : ℝ} (hc : c ∈ T)
    {K : Set E} (hK : IsCompact K) (hzero : ∀ t ∈ T, ∀ x ∉ K, f (t,x) = 0)
    (n : ℕ) :
    HasCompactSupport (fun x : E => repeatedWithin (slab E T) (timeVector E) n f (c,x)) :=
  HasCompactSupport.intro hK (fun x hx => timeEndpointJet_zero_off_support hT hf hc hzero n x hx)

/-- For an already smooth function the same within coefficient is
the ordinary endpoint derivative in the unchanged real time. -/
theorem smooth_normal_jet_eq_iteratedDeriv {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : c ∈ T)
    (n : ℕ) (x : E) :
    repeatedWithin (slab E T) (timeVector E) n f (c,x) =
      iteratedDeriv n (fun t : ℝ => f (t,x)) c := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => f (t,x)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  exact (repeatedWithin_eq_iteratedDerivWithin_slice hT hf.contDiffOn x n hc).trans
    (iteratedDerivWithin_eq_iteratedDeriv hT (h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hc)

end CannasHarness.Smooth.Ch06SlabEndpointJets
