import CannasHarness.Chapter19ActualPrintedSecondVariation
import CannasHarness.Chapter19ActualCompactLegendreHessianBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Cannas, §19.5 p.118, the three separate L² estimates after the
fixed-endpoint second derivative formula. The constants come from the
actual reference jet, uniformly even when the time window is restricted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Filter MeasureTheory Module
open scoped ContDiff Interval Topology

namespace CannasHarness.Ch19ActualSecondVariation

variable {E ι : Type*} [NormedAddCommGroup E]

def squaredMass (a b : ℝ) (u : ℝ → E) : ℝ :=
  ∫ t in a..b, ‖u t‖ ^ 2

def actualL2 (a b : ℝ) (u : ℝ → E) : ℝ := Real.sqrt (squaredMass a b u)

theorem squaredMass_nonnegative {a b : ℝ} (hab : a ≤ b) (u : ℝ → E) :
    0 ≤ squaredMass a b u :=
  intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg ‖u t‖)

theorem actualL2_sq {a b : ℝ} (hab : a ≤ b) (u : ℝ → E) :
    actualL2 a b u ^ 2 = squaredMass a b u :=
  Real.sq_sqrt (squaredMass_nonnegative hab u)

/-- Cauchy–Schwarz for the actual product of two time-varying norms,
including vanishing L² norm, and with the original interval measure. -/
theorem actual_interval_two_norm_cauchy {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (∫ t in a..b, ‖u t‖ * ‖v t‖) ≤ actualL2 a b u * actualL2 a b v := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have memLp_of_cont {w : ℝ → E} (hw : ContinuousOn w (Icc a b)) :
      MemLp w (ENNReal.ofReal 2) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    exact MemLp.of_bound (hw.intervalIntegrable_of_Icc (μ := volume) hab).1.aestronglyMeasurable C
      ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
        (fun t ht => hC t (Ioc_subset_Icc_self ht)))
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (memLp_of_cont hu) (memLp_of_cont hv)
  simpa only [μ, squaredMass, actualL2, Real.sqrt_eq_rpow, Real.rpow_two,
    intervalIntegral.integral_of_le hab] using h

variable [NormedSpace ℝ E] [Fintype ι]

def printedI (B : Basis ι ℝ E) (L : E × E → ℝ) (γ c : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, printedSecondBlock B L (physicalPhase γ a b t) posDirection posDirection
    (c t) (c t)

def printedII (B : Basis ι ℝ E) (L : E × E → ℝ) (γ c : ℝ → E) (a b : ℝ) : ℝ :=
  2 * (∫ t in a..b, printedSecondBlock B L (physicalPhase γ a b t) posDirection velDirection
    (c t) (derivWithin c (window a b) t))

def printedIII (B : Basis ι ℝ E) (L : E × E → ℝ) (γ c : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, printedSecondBlock B L (physicalPhase γ a b t) velDirection velDirection
    (derivWithin c (window a b) t) (derivWithin c (window a b) t)

private theorem phase_hessian_continuous {U : Set E} (hU : IsOpen U)
    {L : E × E → ℝ} (hL : ContDiffOn ℝ ∞ L (U ×ˢ (univ : Set E))) :
    ContinuousOn (phaseHessian L) (U ×ˢ (univ : Set E)) := by
  have hO := hU.prod (isOpen_univ : IsOpen (univ : Set E))
  exact ((hL.fderiv_of_isOpen (m := ∞) hO (by simp)).fderiv_of_isOpen
    (m := ∞) hO (by simp)).continuousOn

private theorem block_integral_abs_bound {a b : ℝ} (hab : a ≤ b)
    (x y : ℝ → E) (B : ℝ → (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ)
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hB : ContinuousOn B (Icc a b)) {C : ℝ} (hC : 0 ≤ C)
    (hBon : ∀ t ∈ Icc a b, ‖B t‖ ≤ C) (f g : E →L[ℝ] (E × E))
    (hf : ∀ z : E, ‖f z‖ = ‖z‖) (hg : ∀ z : E, ‖g z‖ = ‖z‖) :
    |∫ t in a..b, B t (f (x t)) (g (y t))| ≤ C * (actualL2 a b x * actualL2 a b y) := by
  let Q := fun t => B t (f (x t)) (g (y t))
  have hQ : ContinuousOn Q (Icc a b) :=
    (hB.clm_apply (f.continuous.comp_continuousOn hx)).clm_apply
      (g.continuous.comp_continuousOn hy)
  have hd : IntervalIntegrable (fun t => C * (‖x t‖ * ‖y t‖)) volume a b :=
    (continuousOn_const.mul (hx.norm.mul hy.norm)).intervalIntegrable_of_Icc (μ := volume) hab
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      ‖Q t‖ ≤ C * (‖x t‖ * ‖y t‖) := by
    calc
      ‖Q t‖ ≤ ‖B t (f (x t))‖ * ‖g (y t)‖ := (B t (f (x t))).le_opNorm _
      _ ≤ (‖B t‖ * ‖f (x t)‖) * ‖g (y t)‖ :=
        mul_le_mul_of_nonneg_right ((B t).le_opNorm _) (norm_nonneg _)
      _ ≤ C * (‖x t‖ * ‖y t‖) := by
        rw [hf, hg, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hBon t ht) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ‖∫ t in a..b, Q t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in a..b, ‖Q t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, C * (‖x t‖ * ‖y t‖) := intervalIntegral.integral_mono_on hab
      (hQ.norm.intervalIntegrable_of_Icc (μ := volume) hab) hd hpt
    _ = C * (∫ t in a..b, ‖x t‖ * ‖y t‖) := intervalIntegral.integral_const_mul C _
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_interval_two_norm_cauchy hab hx hy) hC

/-- Derive the author's separate constants from the printed fiber Legendre
condition. All variations on every nondegenerate subinterval use the same
constants. In particular KII contains the literal factor 2 in term II. -/
theorem actual_printed_three_uniform_L2_estimates [FiniteDimensional ℝ E]
    (B : Basis ι ℝ E) (U : Set E) (L : E × E → ℝ) (γ : ℝ → E) (p q : ℝ)
    (hpq : p < q) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (window p q)) (hγU : MapsTo γ (window p q) U)
    (hLegendre : ∀ x ∈ U, ∀ v w : E, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y : E => L (x,y))) v w w) :
    ∃ KI KII KIII : ℝ, 0 < KI ∧ 0 < KII ∧ 0 < KIII ∧
      ∀ a b : ℝ, p ≤ a → a < b → b ≤ q → ∀ c : ℝ → E,
        ContDiffOn ℝ 1 c (window a b) →
        let v := derivWithin c (window a b)
        |printedI B L γ c a b| ≤ KI * actualL2 a b c ^ 2 ∧
        |printedII B L γ c a b| ≤ KII * actualL2 a b c * actualL2 a b v ∧
        KIII * actualL2 a b v ^ 2 ≤ printedIII B L γ c a b := by
  let O := U ×ˢ (univ : Set E)
  let H := phaseHessian L
  let z := physicalPhase γ p q
  let K := z '' window p q
  have hO : IsOpen O := hU.prod isOpen_univ
  have hz : ContinuousOn z (window p q) := hγ.continuousOn.prodMk
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) (by simp))
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hz
  have hKn : K.Nonempty := ⟨z p, p, ⟨le_rfl, hpq.le⟩, rfl⟩
  have hKU : K ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγU ht, mem_univ _⟩
  have hH : ContinuousOn H O := phase_hessian_continuous hU hL
  have hOp : Continuous (fun A : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ => ‖A‖) := by
    exact continuous_norm (E := (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ)
  have hnorm : ContinuousOn (fun w : E × E => ‖H w‖) K :=
    hOp.comp_continuousOn (hH.mono hKU)
  obtain ⟨w₀, _, hmax⟩ := hK.exists_isMaxOn hKn hnorm
  let C := ‖H w₀‖
  have hC (w : E × E) (hw : w ∈ K) : ‖H w‖ ≤ C := hmax hw
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨δ, μ, M, _, hμ, _, _, hlow⟩ :=
    CannasHarness.Variation.Short.ch19_compact_jet_hessian_bound hU hL hLegendre hK hKn hKU
  refine ⟨D, 2*D, μ, hD, by positivity, hμ, ?_⟩
  intro a b hpa hab hbq c hc
  let v := derivWithin c (window a b)
  let z' := physicalPhase γ a b
  let M' := fun t => H (z' t)
  have hsub : window a b ⊆ window p q := Icc_subset_Icc hpa hbq
  have hzK : MapsTo z' (window a b) K := by
    intro t ht
    have hwithin := ((hγ.differentiableOn (by simp)) t (hsub ht)).hasDerivWithinAt.mono hsub
    have hd := hwithin.derivWithin (uniqueDiffOn_Icc hab t ht)
    exact ⟨t, hsub ht, Prod.ext rfl hd.symm⟩
  have hz' : ContinuousOn z' (window a b) := (hγ.mono hsub).continuousOn.prodMk
    ((hγ.mono hsub).continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))
  have hM' : ContinuousOn M' (window a b) := hH.comp hz' (fun t ht => hKU (hzK ht))
  have hM'D (t : ℝ) (ht : t ∈ window a b) : ‖M' t‖ ≤ D :=
    (hC (z' t) (hzK ht)).trans (le_max_right _ _)
  have hc₁ : ContinuousOn v (window a b) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hp (w : E) : ‖posDirection w‖ = ‖w‖ := by simp [posDirection, Prod.norm_def]
  have hv (w : E) : ‖velDirection w‖ = ‖w‖ := by simp [velDirection, Prod.norm_def]
  have integrate_block (f g : E →L[ℝ] (E × E)) (u w : ℝ → E) :
      (∫ t in a..b, printedSecondBlock B L (z' t) f g (u t) (w t)) =
      ∫ t in a..b, M' t (f (u t)) (g (w t)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    exact printed_block_actual_hessian O B L (z' t) f g (u t) (w t) hO (hKU (hzK ht)) hL
  change |printedI B L γ c a b| ≤ D * actualL2 a b c ^ 2 ∧
    |printedII B L γ c a b| ≤ (2*D) * actualL2 a b c * actualL2 a b v ∧
    μ * actualL2 a b v ^ 2 ≤ printedIII B L γ c a b
  refine ⟨?_, ?_, ?_⟩
  · rw [printedI, integrate_block posDirection posDirection c c, pow_two]
    exact block_integral_abs_bound hab.le c c M' hc.continuousOn hc.continuousOn hM'
      hD.le hM'D posDirection posDirection hp hp
  · change |2 * (∫ t in a..b, printedSecondBlock B L (z' t) posDirection velDirection
        (c t) (v t))| ≤ _
    rw [integrate_block posDirection velDirection c v, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := block_integral_abs_bound hab.le c v M' hc.continuousOn hc₁ hM'
      hD.le hM'D posDirection velDirection hp hv
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  · change μ * actualL2 a b v ^ 2 ≤
      ∫ t in a..b, printedSecondBlock B L (z' t) velDirection velDirection (v t) (v t)
    rw [integrate_block velDirection velDirection v v, actualL2_sq hab.le,
      squaredMass, ← intervalIntegral.integral_const_mul]
    have hcvel := velDirection.continuous.comp_continuousOn hc₁
    have hQ := (hM'.clm_apply hcvel).clm_apply hcvel
    apply intervalIntegral.integral_mono_on hab.le
      ((continuousOn_const.mul (hc₁.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab.le)
      (hQ.intervalIntegrable_of_Icc (μ := volume) hab.le)
    intro t ht
    have hh := hlow (z' t) (Metric.self_subset_cthickening (δ := δ) K (hzK ht)) 0 (v t)
    change μ*‖v t‖^2 - M*‖(0 : E)‖^2 ≤ M' t (0,v t) (0,v t) at hh
    simpa [velDirection] using hh

#print axioms actual_interval_two_norm_cauchy
#print axioms actualL2_sq
#print axioms actual_printed_three_uniform_L2_estimates
end CannasHarness.Ch19ActualSecondVariation
