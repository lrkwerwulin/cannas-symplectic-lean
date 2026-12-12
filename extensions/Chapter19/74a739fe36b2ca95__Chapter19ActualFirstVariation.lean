import CannasHarness.Chapter19CompactParameterLeibniz
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19ActualFirstVariation
open Ch19ActualEndpointVariation Ch19CompactParameterLeibniz
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The genuine phase of a coordinate path with its own closed-interval velocity. -/
def phase (γ : ℝ → A) (a b t : ℝ) : A × A := (γ t, derivWithin γ (Icc a b) t)

def phaseVariation (γ c : ℝ → A) (a b ε t : ℝ) : A × A := phase γ a b t + ε • phase c a b t

/-- The phase of the actual affine path is actually the affine phase,
including both endpoints; velocity equality is not a premise. -/
theorem phase_endpointVariation (γ c : ℝ → A) (a b ε t : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ ∞ γ (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (ht : t ∈ Icc a b) :
    phase (endpointVariation γ c ε) a b t = phaseVariation γ c a b ε t := by
  apply Prod.ext
  · rfl
  · exact endpointVariation_derivWithin γ c a b ε t hab hg hc ht

theorem phase_continuousOn (γ : ℝ → A) (a b : ℝ) (hab : a < b) (hg : ContDiffOn ℝ ∞ γ (Icc a b)) :
    ContinuousOn (phase γ a b) (Icc a b) :=
  hg.continuousOn.prodMk (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))

/-- Actual old action rewritten using the true affine phase. -/
theorem action_endpointVariation_eq_integral (F : A × A → ℝ) (γ c : ℝ → A) (a b ε : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ ∞ γ (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b)) :
    action F (endpointVariation γ c ε) a b = ∫ t in a..b, F (phaseVariation γ c a b ε t) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact congrArg F (phase_endpointVariation γ c a b ε t hab hg hc ht)

/-- Real Frechet derivative split into the literal position and velocity
partials, derived by chain rules for the two native inclusions. -/
theorem fderiv_split_partials (F : A × A → ℝ) (x v u w : A) (hF : DifferentiableAt ℝ F (x, v)) :
    fderiv ℝ F (x, v) (u, w) = fderiv ℝ (fun y : A => F (y, v)) x u + fderiv ℝ (fun z : A => F (x, z)) v w := by
  have hx := hF.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))
  have hv := hF.hasFDerivAt.comp v ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
  have hxv := congrArg (fun D : A →L[ℝ] ℝ => D u) hx.fderiv
  have hvv := congrArg (fun D : A →L[ℝ] ℝ => D w) hv.fderiv
  have hs : (u, w) = (u, (0 : A)) + ((0 : A), w) := by simp
  rw [hs, map_add]
  change _ = _ at hxv hvv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, Function.comp_def, id_eq] using congrArg₂ (· + ·) hxv.symm hvv.symm

/-- Genuine first-variation parameter derivative with original smooth
endpoint test fields. Admissible parameter radius, actual phase identity,
all compact domination bounds and differentiation under the integral are
proved here, rather than appearing as analytic hypotheses. -/
theorem firstVariation_raw (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hg : IsAdmissible U γ a b (γ a) (γ b)) (hc : IsEndpointVariationField c a b) :
    HasDerivAt (fun ε => action F (endpointVariation γ c ε) a b)
      (∫ t in a..b, fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc a b) t)) (γ t) (c t) +
        fderiv ℝ (fun v : A => F (γ t, v)) (derivWithin γ (Icc a b) t) (derivWithin c (Icc a b) t)) 0 := by
  obtain ⟨r, hr, hadm⟩ := exists_actual_variation_radius U γ c a b hU hg hc
  let K := Icc (-r) r ×ˢ Icc a b
  let P := fun z : ℝ × ℝ => phaseVariation γ c a b z.1 z.2
  let G := fun ε t : ℝ => F (phaseVariation γ c a b ε t)
  let D := fun ε t : ℝ => fderiv ℝ F (phaseVariation γ c a b ε t) (phase c a b t)
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hP0 : ContinuousOn (fun z : ℝ × ℝ => phase γ a b z.2) K :=
    (phase_continuousOn γ a b hab hg.1).comp continuousOn_snd (fun _ hz => hz.2)
  have hP1 : ContinuousOn (fun z : ℝ × ℝ => phase c a b z.2) K :=
    (phase_continuousOn c a b hab hc.1).comp continuousOn_snd (fun _ hz => hz.2)
  have hP : ContinuousOn P K := hP0.add (continuousOn_fst.smul hP1)
  have hmaps : MapsTo P K (U ×ˢ (univ : Set A)) := by
    intro z hz
    refine ⟨?_, mem_univ _⟩
    exact (hadm z.1 (abs_le.mpr hz.1)).2.1 hz.2
  have hGc : ContinuousOn (Function.uncurry G) K := hF.continuousOn.comp hP hmaps
  have hDf := hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  have hDc : ContinuousOn (Function.uncurry D) K := (hDf.comp hP hmaps).clm_apply hP1
  have hderiv : ∀ t ∈ Icc a b, ∀ ε ∈ Ioo (-r) r, HasDerivAt (fun x => G x t) (D ε t) ε := by
    intro t ht ε hε
    have hp := hmaps (show (ε, t) ∈ K from ⟨Ioo_subset_Icc_self hε, ht⟩)
    have hFd := ((hF.differentiableOn (by simp)) _ hp).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
    have hPd : HasDerivAt (fun x : ℝ => phaseVariation γ c a b x t) (phase c a b t) ε := by
      simpa only [phaseVariation, zero_add, one_smul] using! (hasDerivAt_const (𝕜 := ℝ) (c := phase γ a b t) (x := ε)).add ((hasDerivAt_id ε).smul_const (phase c a b t))
    exact hFd.hasFDerivAt.comp_hasDerivAt ε hPd
  have hmain := hasDerivAt_actual_integral G D a b r hab.le hr hGc hDc hderiv
  have heq : (fun ε => action F (endpointVariation γ c ε) a b) = (fun ε => ∫ t in a..b, G ε t) := by
    funext ε
    exact action_endpointVariation_eq_integral F γ c a b ε hab hg.1 hc.1
  rw [heq]
  have hraw : (∫ t in a..b, D 0 t) = ∫ t in a..b,
      fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc a b) t)) (γ t) (c t) +
        fderiv ℝ (fun v : A => F (γ t, v)) (derivWithin γ (Icc a b) t) (derivWithin c (Icc a b) t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    have hp : (γ t, derivWithin γ (Icc a b) t) ∈ U ×ˢ (univ : Set A) := ⟨hg.2.1 ht, mem_univ _⟩
    have hFd := ((hF.differentiableOn (by simp)) _ hp).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
    simpa [D, phaseVariation, phase] using fderiv_split_partials F (γ t) (derivWithin γ (Icc a b) t) (c t) (derivWithin c (Icc a b) t) hFd
  rwa [← hraw]

/-- Exact original necessary stationarity interface, with genuine
parameter derivative existence, not a totalized `deriv` assertion. -/
theorem minimizingEndpointStationarity (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) :
    minimizingEndpointStationarityStatement U F γ a b := by
  intro hab hU hF hg c hc
  have hd := firstVariation_raw U F γ c a b hab hU hF hg.1 hc
  have hz := (minimizing_actual_parameter_local_min U F γ c a b hU hg hc).hasDerivAt_eq_zero hd
  rwa [hz] at hd

#print axioms phase_endpointVariation
#print axioms phase_continuousOn
#print axioms action_endpointVariation_eq_integral
#print axioms fderiv_split_partials
#print axioms firstVariation_raw
#print axioms minimizingEndpointStationarity
end CannasHarness.Variation.Ch19ActualFirstVariation
