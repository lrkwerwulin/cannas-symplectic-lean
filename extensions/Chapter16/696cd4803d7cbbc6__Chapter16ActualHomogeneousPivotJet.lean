import CannasHarness.Chapter16ActualHomogeneousProjectiveZero
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.BigOperators.Pi

/-! The genuine transition of each homogeneous equation and its first
derivative on the actual projective overlap. The correction from the
differentiated scale vanishes only at a true zero of the polynomial. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas Ch16ProjectiveLinearHyperplane

variable {d k : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "N" => ordinaryProjectiveNormalizedRep
local notation "C" => ordinaryStdChart

def homogeneousPivotTransition (i j : Fin (d+1)) :
    OpenPartialHomeomorph (V d) (V d) := (C i).symm.trans (C j)

theorem homogeneousPivotTransition_source_iff (i j : Fin (d+1)) (z : V d) :
    z ∈ (homogeneousPivotTransition i j).source ↔ (N i z).val j ≠ 0 := by
  rw [homogeneousPivotTransition,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,ordinaryStdChart_target]
  simp only [mem_inter_iff,mem_univ,true_and,mem_preimage]
  rw [ordinaryProjectiveNormalizedRep_mk,ordinaryStdChart_source]
  exact mem_coordinatePatch_mk_iff (ordinaryWeights (d+1)) j (N i z)

theorem homogeneousPivotTransition_forward (i j : Fin (d+1)) (p : Q d)
    (hp : p ∈ (C i).source) :
    homogeneousPivotTransition i j (C i p) = C j p := by
  change C j ((C i).symm (C i p)) = C j p
  rw [(C i).left_inv hp]

theorem homogeneousPivotTransition_mem (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    C i p ∈ (homogeneousPivotTransition i j).source := by
  rw [homogeneousPivotTransition,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,ordinaryStdChart_target]
  exact ⟨mem_univ _,by simpa only [mem_preimage,(C i).left_inv hi] using hj⟩

theorem homogeneousPivotTransition_differentiableAt (i j : Fin (d+1)) (z : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source) :
    DifferentiableAt ℂ (homogeneousPivotTransition i j : V d → V d) z :=
  ((ordinaryStdTransition_contDiff i j).differentiableOn (by simp) z hz).differentiableAt
    ((homogeneousPivotTransition i j).open_source.mem_nhds hz)

/-- True normalized homogeneous representatives differ by the reciprocal
of the destination pivot coordinate of the original representative. -/
theorem homogeneousPivotTransition_rep (i j : Fin (d+1)) (z : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source) :
    (N j (homogeneousPivotTransition i j z)).val = ((N i z).val j)⁻¹ • (N i z).val := by
  have hj := (homogeneousPivotTransition_source_iff i j z).mp hz
  funext l
  rcases Fin.eq_self_or_eq_succAbove j l with h | ⟨m,rfl⟩
  · subst l
    change (N j (homogeneousPivotTransition i j z)).val j =
      ((N i z).val j)⁻¹ * (N i z).val j
    rw [ordinaryProjectiveNormalizedRep_pivot,inv_mul_cancel₀ hj]
  · change (N j (homogeneousPivotTransition i j z)).val (j.succAbove m) =
      ((N i z).val j)⁻¹ * (N i z).val (j.succAbove m)
    rw [ordinaryProjectiveNormalizedRep_transverse]
    change C j ((C i).symm z) m = _
    rw [ordinaryProjectiveNormalizedRep_mk,ordinaryStdChart_mk j (N i z) hj,div_eq_mul_inv,mul_comm]

def homogeneousPivotPower (k : ℕ) (i j : Fin (d+1)) (z : V d) : ℂ :=
  (((N i z).val j)⁻¹)^k

theorem homogeneousPivotPower_ne_zero (i j : Fin (d+1)) (z : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source) :
    homogeneousPivotPower k i j z ≠ 0 :=
  pow_ne_zero k (inv_ne_zero ((homogeneousPivotTransition_source_iff i j z).mp hz))

theorem homogeneousPivotPower_differentiableAt (i j : Fin (d+1)) (z : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source) :
    DifferentiableAt ℂ (homogeneousPivotPower k i j) z := by
  let L := actualProjectiveComplexCoordinate j
  have hr : ContDiff ℂ ω (fun x : V d => (N i x).val j) :=
    L.contDiff.comp (ordinaryProjectiveNormalizedRep_val_smooth i)
  exact ((hr.differentiable (by simp) z).inv ((homogeneousPivotTransition_source_iff i j z).mp hz)).pow k

/-- Off the zero set as well, the two dehomogenized functions differ on
the true overlap by the predicted power of the true pivot scalar. -/
theorem actualHomogeneousDehomogenize_transition (P : ActualHomogeneousPolynomial (d+1) k)
    (i j : Fin (d+1)) (z : V d) (hz : z ∈ (homogeneousPivotTransition i j).source) :
    actualHomogeneousDehomogenize P j (homogeneousPivotTransition i j z) =
      homogeneousPivotPower k i j z * actualHomogeneousDehomogenize P i z := by
  unfold actualHomogeneousDehomogenize homogeneousPivotPower
  rw [homogeneousPivotTransition_rep i j z hz,P.eval_smul]

theorem actualHomogeneousDehomogenize_transition_fderiv_at_zero
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (z : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source)
    (hzero : actualHomogeneousDehomogenize P i z = 0) :
    (fderiv ℂ (actualHomogeneousDehomogenize P j) (homogeneousPivotTransition i j z)).comp
        (fderiv ℂ (homogeneousPivotTransition i j : V d → V d) z) =
      homogeneousPivotPower k i j z • fderiv ℂ (actualHomogeneousDehomogenize P i) z := by
  let T := homogeneousPivotTransition i j
  let G := homogeneousPivotPower k i j
  let f := actualHomogeneousDehomogenize P i
  let g := actualHomogeneousDehomogenize P j
  have hf : DifferentiableAt ℂ f z :=
    (actualHomogeneousDehomogenize_analytic P i).differentiable (by simp) z
  have hg : DifferentiableAt ℂ g (T z) :=
    (actualHomogeneousDehomogenize_analytic P j).differentiable (by simp) (T z)
  have hT := homogeneousPivotTransition_differentiableAt i j z hz
  have hG : DifferentiableAt ℂ G z := homogeneousPivotPower_differentiableAt (k := k) i j z hz
  have hC := hg.hasFDerivAt.comp z hT.hasFDerivAt
  have hF : HasFDerivAt (G * f) (G z • fderiv ℂ f z) z := by
    have hfz : f z = 0 := hzero
    apply (hG.hasFDerivAt.mul hf.hasFDerivAt).congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    change G z * fderiv ℂ f z u + f z * fderiv ℂ G z u = G z * fderiv ℂ f z u
    rw [hfz,zero_mul,add_zero]
  have hE : (g ∘ (T : V d → V d)) =ᶠ[𝓝 z] G * f :=
    Filter.mem_of_superset (T.open_source.mem_nhds hz)
      (fun y hy => actualHomogeneousDehomogenize_transition P i j y hy)
  exact hC.fderiv.symm.trans (hF.congr_of_eventuallyEq hE).fderiv

theorem actualHomogeneousDehomogenize_transition_fderiv_kernel
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (z u : V d)
    (hz : z ∈ (homogeneousPivotTransition i j).source)
    (hzero : actualHomogeneousDehomogenize P i z = 0) :
    fderiv ℂ (actualHomogeneousDehomogenize P j) (homogeneousPivotTransition i j z)
      (fderiv ℂ (homogeneousPivotTransition i j : V d → V d) z u) = 0 ↔
    fderiv ℂ (actualHomogeneousDehomogenize P i) z u = 0 := by
  have hd := DFunLike.congr_fun (actualHomogeneousDehomogenize_transition_fderiv_at_zero P i j z hz hzero) u
  change fderiv ℂ (actualHomogeneousDehomogenize P j) (homogeneousPivotTransition i j z)
      (fderiv ℂ (homogeneousPivotTransition i j : V d → V d) z u) =
    homogeneousPivotPower k i j z * fderiv ℂ (actualHomogeneousDehomogenize P i) z u at hd
  rw [hd,mul_eq_zero]
  exact or_iff_right (homogeneousPivotPower_ne_zero i j z hz)

theorem actualHomogeneousDehomogenize_fderiv_nonzero_transfer
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source)
    (hp : p ∈ actualHomogeneousProjectiveZero P)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) ≠ 0) :
    fderiv ℂ (actualHomogeneousDehomogenize P j) (C j p) ≠ 0 := by
  intro hz
  apply h
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) u = 0
  have ht := homogeneousPivotTransition_mem i j p hi hj
  have hzero := (actualHomogeneousDehomogenize_chart_zero_iff P i p hi).mp hp
  apply (actualHomogeneousDehomogenize_transition_fderiv_kernel P i j (C i p) u ht hzero).mp
  rw [homogeneousPivotTransition_forward i j p hi,hz]
  rfl

theorem actualHomogeneousDehomogenize_fderiv_nonzero_iff
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source)
    (hp : p ∈ actualHomogeneousProjectiveZero P) :
    fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) ≠ 0 ↔
      fderiv ℂ (actualHomogeneousDehomogenize P j) (C j p) ≠ 0 :=
  ⟨actualHomogeneousDehomogenize_fderiv_nonzero_transfer P i j p hi hj hp,
    actualHomogeneousDehomogenize_fderiv_nonzero_transfer P j i p hj hi hp⟩

/-- The nonzero differential is equivalent to a genuine coordinate partial,
exactly the independent local complex IFT input, not an external regularity axiom. -/
theorem actualAffineDifferential_nonzero_iff_exists_partial (L : V d →L[ℂ] ℂ) :
    L ≠ 0 ↔ ∃ i : Fin d, L (Pi.single i (1 : ℂ)) ≠ 0 := by
  constructor
  · intro hn
    by_contra h
    push Not at h
    apply hn
    apply ContinuousLinearMap.ext
    intro z
    calc
      L z = L (∑ i : Fin d, (z i) • Pi.single i (1 : ℂ)) := congrArg L (pi_eq_sum_univ' z)
      _ = (0 : V d →L[ℂ] ℂ) z := by rw [map_sum]; simp only [map_smul,h,smul_zero,Finset.sum_const_zero,zero_apply]
  · rintro ⟨i,hi⟩ h
    exact hi (by rw [h]; rfl)

theorem actualHomogeneousDehomogenize_exists_partial_iff
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source)
    (hp : p ∈ actualHomogeneousProjectiveZero P) :
    (∃ a : Fin d, fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single a (1 : ℂ)) ≠ 0) ↔
    (∃ b : Fin d, fderiv ℂ (actualHomogeneousDehomogenize P j) (C j p) (Pi.single b (1 : ℂ)) ≠ 0) :=
  (actualAffineDifferential_nonzero_iff_exists_partial _).symm.trans
    ((actualHomogeneousDehomogenize_fderiv_nonzero_iff P i j p hi hj hp).trans
      (actualAffineDifferential_nonzero_iff_exists_partial _))

#print axioms homogeneousPivotTransition_source_iff
#print axioms homogeneousPivotTransition_rep
#print axioms homogeneousPivotPower_ne_zero
#print axioms actualHomogeneousDehomogenize_transition
#print axioms actualHomogeneousDehomogenize_transition_fderiv_at_zero
#print axioms actualHomogeneousDehomogenize_transition_fderiv_kernel
#print axioms actualHomogeneousDehomogenize_fderiv_nonzero_iff
#print axioms actualAffineDifferential_nonzero_iff_exists_partial
#print axioms actualHomogeneousDehomogenize_exists_partial_iff
end CannasHarness.Ch16RegularProjectiveHypersurface
