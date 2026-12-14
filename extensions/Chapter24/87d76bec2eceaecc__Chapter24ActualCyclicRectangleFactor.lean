import CannasHarness.Chapter24ActualDarbouxReductionRows
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Cannas §24.2: the genuine descended local Hamiltonian on a
prescribed product rectangle with connected open interval fibers.
This is stronger than shrinking to a centered ball but does not claim
factorization on arbitrary or global Darboux windows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualCyclicRectangleFactor
open Chapter24ActualDarbouxReductionRows

variable {n : ℕ}

/-- Full remaining family's genuine coordinates include the fixed-level
parameter itself; only the unused position is erased. -/
def rectangleFamilyCoordinates (z : Full n) : Reduced n × ℝ :=
  (retained z,z.2.2)

def cyclicProductRectangle (O : Set (Reduced n × ℝ)) (l u : ℝ) : Set (Full n) :=
  {z | rectangleFamilyCoordinates z ∈ O ∧ z.1.2 ∈ Ioo l u}

def anchorRealSection (a : ℝ) (p : Reduced n × ℝ) : Full n :=
  fixedSlice a p.2 p.1

def anchorHamiltonian (H : Full n → ℝ) (a : ℝ) : Reduced n × ℝ → ℝ :=
  H ∘ anchorRealSection a

theorem cyclicProductRectangle_open {O : Set (Reduced n × ℝ)} (hO : IsOpen O)
    (l u : ℝ) : IsOpen (cyclicProductRectangle O l u) := by
  have hq : Continuous (rectangleFamilyCoordinates : Full n → Reduced n × ℝ) :=
    (continuous_fst.fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  exact (hO.preimage hq).inter (isOpen_Ioo.preimage continuous_fst.snd)

theorem rectangleFamilyCoordinates_anchor (a : ℝ) (p : Reduced n × ℝ) :
    rectangleFamilyCoordinates (anchorRealSection a p) = p := rfl

theorem rectangleFamilyCoordinates_image {O : Set (Reduced n × ℝ)} {l u a : ℝ}
    (ha : a ∈ Ioo l u) :
    rectangleFamilyCoordinates '' cyclicProductRectangle O l u = O := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.1
  · intro hp
    exact ⟨anchorRealSection a p,⟨hp,ha⟩,rectangleFamilyCoordinates_anchor a p⟩

private theorem anchorRealSection_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (anchorRealSection a : (Reduced n × ℝ) → Full n) :=
  (contDiff_fst.fst.prodMk contDiff_const).prodMk
    (contDiff_fst.snd.prodMk contDiff_snd)

private theorem actual_cyclic_fiber_derivative (p : Reduced n × ℝ) (a : ℝ) :
    HasDerivAt (fun s => anchorRealSection s p) (lastPosition : Full n) a := by
  exact HasFDerivAtFilter.prodMk
    (HasFDerivAtFilter.prodMk (hasDerivAt_const a p.1.1) (hasDerivAt_id' a))
    (HasFDerivAtFilter.prodMk (hasDerivAt_const a p.1.2) (hasDerivAt_const a p.2))

/-- The prescribed rectangle result, not a claim that an arbitrary chart
has a single connected fiber over each retained point. -/
theorem anchorHamiltonian_factors_on_rectangle
    {O : Set (Reduced n × ℝ)} (hO : IsOpen O) {l u a : ℝ} (ha : a ∈ Ioo l u)
    (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u))
    (hzero : ∀ z ∈ cyclicProductRectangle O l u,
      fderiv ℝ H z (lastPosition : Full n) = 0) :
    EqOn H (anchorHamiltonian H a ∘ rectangleFamilyCoordinates) (cyclicProductRectangle O l u) := by
  intro z hz
  let p := rectangleFamilyCoordinates z
  have hMem (s : ℝ) (hs : s ∈ Ioo l u) : anchorRealSection s p ∈ cyclicProductRectangle O l u :=
    ⟨hz.1,hs⟩
  have hD (s : ℝ) (hs : s ∈ Ioo l u) :
      HasDerivAt (H ∘ fun v => anchorRealSection v p) 0 s := by
    have h := ((hH.differentiableOn (by simp) _ (hMem s hs)).differentiableAt
      ((cyclicProductRectangle_open hO l u).mem_nhds (hMem s hs))).hasFDerivAt.comp_hasDerivAt s
      (actual_cyclic_fiber_derivative p s)
    rwa [hzero _ (hMem s hs)] at h
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo l u).isPreconnected
    (fun s hs => (hD s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hD s hs).deriv) (show z.1.2 ∈ Ioo l u from hz.2) ha
  simpa only [p,anchorRealSection,rectangleFamilyCoordinates,retained,Prod.mk.eta,
    anchorHamiltonian,fixedSlice,Function.comp_apply] using h

theorem anchorHamiltonian_smooth_on_family
    {O : Set (Reduced n × ℝ)} {l u a : ℝ} (ha : a ∈ Ioo l u)
    (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u)) :
    ContDiffOn ℝ ∞ (anchorHamiltonian H a) O :=
  hH.comp (anchorRealSection_contDiff a).contDiffOn (fun _ hp => ⟨hp,ha⟩)

/-- Uniqueness belongs on O, not on the arbitrary values assigned beyond
the chosen rectangle. The result also compares different anchor sections. -/
theorem anchorHamiltonian_unique_on_family
    {O : Set (Reduced n × ℝ)} {l u a : ℝ} (ha : a ∈ Ioo l u)
    (H : Full n → ℝ) (K : Reduced n × ℝ → ℝ)
    (hF : EqOn H (K ∘ rectangleFamilyCoordinates) (cyclicProductRectangle O l u)) :
    EqOn K (anchorHamiltonian H a) O := by
  intro p hp
  exact (hF (show anchorRealSection a p ∈ cyclicProductRectangle O l u from ⟨hp,ha⟩)).symm

theorem anchorHamiltonian_independent_of_section
    {O : Set (Reduced n × ℝ)} (hO : IsOpen O) {l u a b : ℝ}
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u))
    (hzero : ∀ z ∈ cyclicProductRectangle O l u,
      fderiv ℝ H z (lastPosition : Full n) = 0) :
    EqOn (anchorHamiltonian H a) (anchorHamiltonian H b) O :=
  anchorHamiltonian_unique_on_family hb H (anchorHamiltonian H a)
    (anchorHamiltonian_factors_on_rectangle hO ha H hH hzero)

#print axioms cyclicProductRectangle_open
#print axioms rectangleFamilyCoordinates_image
#print axioms anchorHamiltonian_factors_on_rectangle
#print axioms anchorHamiltonian_smooth_on_family
#print axioms anchorHamiltonian_unique_on_family
#print axioms anchorHamiltonian_independent_of_section
end CannasHarness.Chapter24ActualCyclicRectangleFactor
