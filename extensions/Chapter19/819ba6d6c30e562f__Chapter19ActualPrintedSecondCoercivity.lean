import CannasHarness.Chapter19ActualPrintedSecondEstimates
import CannasHarness.Chapter19ActualSharpFixedEndpointWirtinger
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The strict comparison of the same three printed integrals on short
subintervals. Parseval extends the existing sharp scalar bound to actual
Euclidean vector paths, without redoing its proof or the short minimum theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

noncomputable section
open Set MeasureTheory Filter Module
open scoped ContDiff Interval Topology RealInnerProductSpace

namespace CannasHarness.Ch19ActualSecondVariation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply the exact scalar Dirichlet inequality to the actual orthonormal
coordinates of the same path and its true time derivative. -/
theorem actual_euclidean_fixed_endpoint_wirtinger [FiniteDimensional ℝ E]
    {c : ℝ → E} {a b : ℝ} (hab : a < b) (hc : ContDiffOn ℝ 1 c (window a b))
    (ha : c a = 0) (hb : c b = 0) :
    (Real.pi ^ 2 / (b-a) ^ 2) * squaredMass a b c ≤
      squaredMass a b (derivWithin c (window a b)) := by
  let B := stdOrthonormalBasis ℝ E
  let v := derivWithin c (window a b)
  let f := fun i (t : ℝ) => innerSL ℝ (B i) (c t)
  let g := fun i (t : ℝ) => innerSL ℝ (B i) (v t)
  have hv : ContinuousOn v (window a b) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hf i : ContDiffOn ℝ 1 (f i) (window a b) :=
    (innerSL ℝ (B i)).contDiff.comp_contDiffOn hc
  have hg i : ContinuousOn (g i) (window a b) :=
    (innerSL ℝ (B i)).continuous.comp_continuousOn hv
  have hder i t (ht : t ∈ window a b) :
      derivWithin (f i) (window a b) t = g i t := by
    have hd := ((hc.differentiableOn (by simp)) t ht).hasDerivWithinAt
    exact ((innerSL ℝ (B i)).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  have each i : (Real.pi^2/(b-a)^2) * (∫ t in a..b, (f i t)^2) ≤
      ∫ t in a..b, (g i t)^2 := by
    have live := CannasHarness.Variation.SharpWirtinger.ch19_sharp_fixed_endpoint_wirtinger
      hab (hf i) (by simp [f,ha]) (by simp [f,hb])
    have hi : (∫ t in a..b, (derivWithin (f i) (window a b) t)^2) =
        ∫ t in a..b, (g i t)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      change (derivWithin (f i) (window a b) t)^2 = (g i t)^2
      rw [hder i t ht]
    exact live.trans_eq hi
  have hx : squaredMass a b c = ∑ i, (∫ t in a..b, (f i t)^2) := by
    unfold squaredMass
    rw [← intervalIntegral.integral_finsetSum
      (fun i _ => ((hf i).continuousOn.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le)]
    exact intervalIntegral.integral_congr (fun t _ => (B.sum_sq_inner_right (c t)).symm)
  have hy : squaredMass a b v = ∑ i, (∫ t in a..b, (g i t)^2) := by
    unfold squaredMass
    rw [← intervalIntegral.integral_finsetSum
      (fun i _ => ((hg i).pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le)]
    exact intervalIntegral.integral_congr (fun t _ => (B.sum_sq_inner_right (v t)).symm)
  rw [hx, hy, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => each i)

omit [InnerProductSpace ℝ E] in
private theorem actual_mass_pos {c : ℝ → E} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn c (window a b)) (ha : c a = 0) (hb : c b = 0)
    (hnon : ∃ t ∈ window a b, c t ≠ 0) :
    0 < squaredMass a b c := by
  let f := fun t => ‖c t‖^2
  have hcf : ContinuousOn f (window a b) := hc.norm.pow 2
  have hI := hcf.intervalIntegrable_of_Icc (μ := volume) hab.le
  refine lt_of_le_of_ne (squaredMass_nonnegative hab.le c) ?_
  intro heq
  have hz : f =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Eventually.of_forall (fun t => sq_nonneg ‖c t‖)) hI).mp heq.symm
  have ho := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hz
  have hz' := Measure.eqOn_open_of_ae_eq (μ := volume) ho isOpen_Ioo (hcf.mono Ioo_subset_Icc_self)
    continuousOn_const
  obtain ⟨t, ht, hct⟩ := hnon
  have ht₀ : a < t :=
    lt_of_le_of_ne ht.1 (fun h => hct (h ▸ ha))
  have ht₁ : t < b :=
    lt_of_le_of_ne ht.2 (fun h => hct (h.symm ▸ hb))
  have htpos : 0 < f t := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hct)
  exact htpos.ne' (hz' ⟨ht₀,ht₁⟩)

/-- The exact scalar sufficient cutoff for comparing the three terms.
There is no assumed criticality or minimum premise. -/
theorem actual_printed_strict_comparison [FiniteDimensional ℝ E] [Fintype ι]
    (B : Basis ι ℝ E) (L : E × E → ℝ) (γ c : ℝ → E) {a b KI KII KIII : ℝ}
    (hab : a < b) (hc : ContDiffOn ℝ 1 c (window a b)) (ha : c a = 0) (hb : c b = 0)
    (hnon : ∃ t ∈ window a b, c t ≠ 0) (hI : 0 ≤ KI) (hII : 0 ≤ KII)
    (hsmall : KI*((b-a)/Real.pi)^2 + KII*((b-a)/Real.pi) < KIII)
    (hbounds :
      let v := derivWithin c (window a b)
      |printedI B L γ c a b| ≤ KI * actualL2 a b c ^ 2 ∧
      |printedII B L γ c a b| ≤ KII * actualL2 a b c * actualL2 a b v ∧
      KIII * actualL2 a b v ^ 2 ≤ printedIII B L γ c a b) :
    |printedI B L γ c a b| + |printedII B L γ c a b| < printedIII B L γ c a b := by
  let v := derivWithin c (window a b)
  let k := (b-a)/Real.pi
  let x := actualL2 a b c
  let y := actualL2 a b v
  have hk : 0 < k := div_pos (sub_pos.mpr hab) Real.pi_pos
  have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hW := actual_euclidean_fixed_endpoint_wirtinger hab hc ha hb
  have hmass := actual_mass_pos hab hc.continuousOn ha hb hnon
  have hcoef : 0 < Real.pi^2/(b-a)^2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (sub_pos.mpr hab))
  have hy₂ : 0 < y^2 := by
    rw [show y^2 = squaredMass a b v from actualL2_sq hab.le v]
    exact (mul_pos hcoef hmass).trans_le hW
  have hxy₂ : x^2 ≤ k^2 * y^2 := by
    change actualL2 a b c ^ 2 ≤ k^2 * actualL2 a b v ^ 2
    rw [actualL2_sq hab.le, actualL2_sq hab.le]
    have hh := mul_le_mul_of_nonneg_left hW (sq_nonneg k)
    have hcancel : k^2 * (Real.pi^2/(b-a)^2) = 1 := by
      dsimp [k]
      field_simp [Real.pi_pos.ne', sub_ne_zero.mpr hab.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hh
  have hxy : x ≤ k*y :=
    (sq_le_sq₀ hx₀ (mul_nonneg hk.le hy₀)).mp (by simpa only [mul_pow] using hxy₂)
  change |printedI B L γ c a b| ≤ KI*x^2 ∧ |printedII B L γ c a b| ≤ KII*x*y ∧
    KIII*y^2 ≤ printedIII B L γ c a b at hbounds
  have hpos : KI*x^2 ≤ (KI*k^2)*y^2 :=
    (mul_le_mul_of_nonneg_left hxy₂ hI).trans_eq (mul_assoc KI _ _).symm
  have hmix : KII*x*y ≤ (KII*k)*y^2 := by
    calc
      _ ≤ KII*(k*y)*y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hII) hy₀
      _ = _ := by ring
  have hcut := mul_lt_mul_of_pos_right hsmall hy₂
  rw [add_mul] at hcut
  have hsum := add_le_add (hbounds.1.trans hpos) (hbounds.2.1.trans hmix)
  exact hsum.trans_lt (hcut.trans_le hbounds.2.2)

/-- A uniform, explicit strictly positive length allowance for the fixed
reference arc. The conclusion is strict positivity of the true second
parameter derivative, not a claim of a local minimum. -/
theorem actual_printed_uniform_short_positive_second_derivative
    [FiniteDimensional ℝ E] [Fintype ι]
    (B : Basis ι ℝ E) (U : Set E) (L : E × E → ℝ) (γ : ℝ → E) (p q : ℝ)
    (hpq : p < q) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (window p q)) (hγU : MapsTo γ (window p q) U)
    (hLegendre : ∀ x ∈ U, ∀ v w : E, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y : E => L (x,y))) v w w) :
    ∃ KI KII KIII : ℝ, 0 < KI ∧ 0 < KII ∧ 0 < KIII ∧
      0 < Real.pi * min 1 (KIII/(KI+KII)) ∧
      ∀ a b : ℝ, p ≤ a → a < b → b ≤ q → b-a < Real.pi * min 1 (KIII/(KI+KII)) →
        ∀ c : ℝ → E, ContDiffOn ℝ ∞ c (window a b) → c a = 0 → c b = 0 →
          (∃ t ∈ window a b, c t ≠ 0) →
          (|printedI B L γ c a b| + |printedII B L γ c a b| < printedIII B L γ c a b) ∧
          0 < deriv (deriv (fun e => physicalAction L (affinePath γ c e) a b)) 0 := by
  obtain ⟨KI,KII,KIII,hI,hII,hIII, hbounds⟩ :=
    actual_printed_three_uniform_L2_estimates B U L γ p q hpq hU hL hγ hγU hLegendre
  have hpos := add_pos hI hII
  have hθ : 0 < min 1 (KIII/(KI+KII)) := lt_min zero_lt_one (div_pos hIII hpos)
  refine ⟨KI,KII,KIII,hI,hII,hIII,mul_pos Real.pi_pos hθ,?_⟩
  intro a b hpa hab hbq ht c hc ha hb hnon
  let k := (b-a)/Real.pi
  have hk : 0 < k := div_pos (sub_pos.mpr hab) Real.pi_pos
  have hκ : k < min 1 (KIII/(KI+KII)) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by rwa [mul_comm] )
  have hk₁ : k < 1 := hκ.trans_le (min_le_left _ _)
  have hk₂ : k < KIII/(KI+KII) := hκ.trans_le (min_le_right _ _)
  have hkq : k^2 ≤ k := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hk₁.le hk.le
  have hcut : KI*k^2+KII*k < KIII := calc
    _ ≤ KI*k+KII*k := add_le_add (mul_le_mul_of_nonneg_left hkq hI.le) le_rfl
    _ = k*(KI+KII) := by ring
    _ < _ := (lt_div_iff₀ hpos).mp hk₂
  have hc₁ : ContDiffOn ℝ 1 c (window a b) := hc.of_le (by simp)
  have hd := actual_printed_strict_comparison B L γ c hab hc₁ ha hb hnon
    hI.le hII.le hcut (hbounds a b hpa hab hbq c hc₁)
  have hsub : window a b ⊆ window p q := Icc_subset_Icc hpa hbq
  have hvar := actual_printed_action_second_variation B U L γ c a b hab hU hL
    (hγ.mono hsub) hc (hγU.mono_left hsub) ha hb
  have heq : deriv (deriv (fun e => physicalAction L (affinePath γ c e) a b)) 0 =
      printedI B L γ c a b + printedII B L γ c a b + printedIII B L γ c a b := hvar.deriv
  refine ⟨hd,?_⟩
  rw [heq]
  linarith [neg_abs_le (printedI B L γ c a b), neg_abs_le (printedII B L γ c a b)]

#print axioms actual_euclidean_fixed_endpoint_wirtinger
#print axioms actual_printed_strict_comparison
#print axioms actual_printed_uniform_short_positive_second_derivative
end CannasHarness.Ch19ActualSecondVariation
