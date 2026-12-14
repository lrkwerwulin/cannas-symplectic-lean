import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Genuine first-order jets and mixed partials of nonaffine fixed-time variations.
Only the closed parameter/time rectangle is assumed smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Ch19ActualFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev window (a b : ℝ) : Set ℝ := Icc a b
abbrev rectangle (r a b : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ window a b

def eParam : ℝ × ℝ := (1, 0)
def eTime : ℝ × ℝ := (0, 1)

def parameterField (G : ℝ × ℝ → E) (r a b : ℝ) (z : ℝ × ℝ) : E :=
  fderivWithin ℝ G (rectangle r a b) z eParam

def timeField (G : ℝ × ℝ → E) (r a b : ℝ) (z : ℝ × ℝ) : E :=
  fderivWithin ℝ G (rectangle r a b) z eTime

def mixedField (G : ℝ × ℝ → E) (r a b : ℝ) (z : ℝ × ℝ) : E :=
  fderivWithin ℝ (fderivWithin ℝ G (rectangle r a b)) (rectangle r a b) z eParam eTime

def familyPhase (G : ℝ × ℝ → E) (r a b : ℝ) (z : ℝ × ℝ) : E × E :=
  (G z, timeField G r a b z)

theorem uniqueDiff_rectangle {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    UniqueDiffOn ℝ (rectangle r a b) :=
  (uniqueDiffOn_Icc (by linarith : -r < r)).prod (uniqueDiffOn_Icc hab)

private theorem closure_interior_rectangle {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    closure (interior (rectangle r a b)) = rectangle r a b := by
  unfold rectangle window
  rw [interior_prod_eq, closure_prod_eq, closure_interior_Icc (by linarith : -r ≠ r),
    closure_interior_Icc (ne_of_lt hab)]

private theorem firstFDeriv_smooth {G : ℝ × ℝ → E} {r a b : ℝ}
    (hs : UniqueDiffOn ℝ (rectangle r a b))
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ G (rectangle r a b)) (rectangle r a b) :=
  hG.fderivWithin hs (by simp)

theorem family_jet_smooth {G : ℝ × ℝ → E} {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b)) :
    ContDiffOn ℝ ∞ (parameterField G r a b) (rectangle r a b) ∧
    ContDiffOn ℝ ∞ (timeField G r a b) (rectangle r a b) ∧
    ContDiffOn ℝ ∞ (mixedField G r a b) (rectangle r a b) := by
  have hs := uniqueDiff_rectangle hr hab
  have hD := firstFDeriv_smooth hs hG
  have hDD := firstFDeriv_smooth hs hD
  exact ⟨hD.clm_apply contDiffOn_const, hD.clm_apply contDiffOn_const,
    (hDD.clm_apply contDiffOn_const).clm_apply contDiffOn_const⟩

theorem family_slice_smooth {G : ℝ × ℝ → E} {r a b ε : ℝ}
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b)) (hε : ε ∈ Icc (-r) r) :
    ContDiffOn ℝ ∞ (fun t => G (ε, t)) (window a b) :=
  hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht => ⟨hε, ht⟩)

private theorem hasDerivWithinAt_vert (s : Set ℝ) (ε t : ℝ) :
    HasDerivWithinAt (fun x : ℝ => (ε, x)) eTime s t :=
  (hasDerivWithinAt_const (c := ε) (x := t) (s := s)).prodMk
    (hasDerivWithinAt_id t s)

private theorem hasDerivWithinAt_horiz (s : Set ℝ) (ε t : ℝ) :
    HasDerivWithinAt (fun x : ℝ => (x, t)) eParam s ε :=
  (hasDerivWithinAt_id ε s).prodMk
    (hasDerivWithinAt_const (c := t) (x := ε) (s := s))

theorem family_actual_velocity {G : ℝ × ℝ → E} {r a b ε t : ℝ} (_hr : 0 < r)
    (hab : a < b) (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hε : ε ∈ Icc (-r) r) (ht : t ∈ window a b) :
    derivWithin (fun x => G (ε, x)) (window a b) t = timeField G r a b (ε, t) := by
  have h := (hG.differentiableOn (by simp) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt
  exact (h.comp_hasDerivWithinAt t (hasDerivWithinAt_vert (window a b) ε t)
    (fun _ hx => ⟨hε, hx⟩)).derivWithin ((uniqueDiffOn_Icc hab) t ht)

theorem family_hasDerivWithinAt_parameter_phase {G : ℝ × ℝ → E} {r a b ε t : ℝ}
    (hr : 0 < r) (hab : a < b) (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hε : ε ∈ Icc (-r) r) (ht : t ∈ window a b) :
    HasDerivWithinAt (fun e => familyPhase G r a b (e, t))
      (parameterField G r a b (ε, t), mixedField G r a b (ε, t)) (Icc (-r) r) ε := by
  have hD := firstFDeriv_smooth (uniqueDiff_rectangle hr hab) hG
  have hpath := hasDerivWithinAt_horiz (Icc (-r) r) ε t
  have hmap : MapsTo (fun e : ℝ => (e, t)) (Icc (-r) r) (rectangle r a b) :=
    fun _ he => ⟨he, ht⟩
  have h1 := ((hG.differentiableOn (by simp) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt)
    |>.comp_hasDerivWithinAt ε hpath hmap
  have h2 := ((hD.differentiableOn (by simp) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt)
    |>.comp_hasDerivWithinAt ε hpath hmap
  have h2' : HasDerivWithinAt (fun x => timeField G r a b (x,t))
      (mixedField G r a b (ε,t)) (Icc (-r) r) ε := by
    simpa only [timeField, mixedField, Function.comp_apply, map_zero, add_zero] using
      (h2.clm_apply (hasDerivWithinAt_const (c := eTime) (x := ε) (s := Icc (-r) r)))
  exact HasDerivWithinAt.prodMk h1 h2' 

theorem actual_mixed_partials_within {G : ℝ × ℝ → E} {r a b ε t : ℝ}
    (hr : 0 < r) (hab : a < b) (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hε : ε ∈ Icc (-r) r) (ht : t ∈ window a b) :
    HasDerivWithinAt (fun x => parameterField G r a b (ε, x))
      (mixedField G r a b (ε, t)) (window a b) t := by
  have hs := uniqueDiff_rectangle hr hab
  have hD := firstFDeriv_smooth hs hG
  have h2 := ((hD.differentiableOn (by simp) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt)
    |>.comp_hasDerivWithinAt t (hasDerivWithinAt_vert (window a b) ε t) (fun _ hx => ⟨hε, hx⟩)
  have horder : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hsym := (hG (ε, t) ⟨hε, ht⟩).isSymmSndFDerivWithinAt horder hs
    (by rw [closure_interior_rectangle hr hab]; exact ⟨hε, ht⟩) ⟨hε, ht⟩
  have h := h2.clm_apply (hasDerivWithinAt_const (c := eParam) (x := t) (s := window a b))
  rw [show mixedField G r a b (ε, t) =
      fderivWithin ℝ (fderivWithin ℝ G (rectangle r a b)) (rectangle r a b) (ε, t) eTime eParam
      from hsym.eq eParam eTime]
  simpa only [parameterField, Function.comp_apply, map_zero, add_zero] using h

theorem parameter_field_endpoint_eq_zero {G : ℝ × ℝ → E} {r a b ε t : ℝ}
    (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hε : ε ∈ Icc (-r) r) (ht : t ∈ window a b)
    (hfixed : ∀ q ∈ Icc (-r) r, G (q, t) = G (0, t)) :
    parameterField G r a b (ε, t) = 0 := by
  have hmap : MapsTo (fun q : ℝ => (q,t)) (Icc (-r) r) (rectangle r a b) :=
    fun _ hq => ⟨hq, ht⟩
  have h := ((hG.differentiableOn (by simp) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt)
    |>.comp_hasDerivWithinAt ε (hasDerivWithinAt_horiz (Icc (-r) r) ε t) hmap
  have hc := (hasDerivWithinAt_const (c := G (0, t)) (x := ε) (s := Icc (-r) r))
    |>.congr hfixed (hfixed ε hε)
  exact (h.derivWithin ((uniqueDiffOn_Icc (by linarith : -r < r)) ε hε)).symm.trans
    (hc.derivWithin ((uniqueDiffOn_Icc (by linarith : -r < r)) ε hε))

#print axioms uniqueDiff_rectangle
#print axioms family_jet_smooth
#print axioms family_slice_smooth
#print axioms family_actual_velocity
#print axioms family_hasDerivWithinAt_parameter_phase
#print axioms actual_mixed_partials_within
#print axioms parameter_field_endpoint_eq_zero

end CannasHarness.Ch19ActualFamily
