import CannasHarness.Chapter30ActualIntegratePolynomialSamples
import CannasHarness.Chapter30ActualReducedChartDensityPolynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual native reduced Liouville mass of one original
Borel base chart cell is polynomial. Precompact chart cells
yield actual integrable clock samples; the polynomial
integration lemma then derives all coefficient integrability. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold BigOperators Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [MeasurableSpace B] [BorelSpace B]
local notation "E" => RealCoordinates (2*n)
variable {c : ℝ}
local notation "I" => Ioo (-c) c

/-- Explicitly chosen distinct sample times, all within the
same actually nondegenerate affine pencil. -/
private theorem actual_compact_clock_samples (hc : 0<c) :
    ∃ s : Fin (n+1)→ℝ, Injective s ∧ ∀ i, s i∈I := by
  let a : ℝ := c / ((n+1:ℕ):ℝ)
  have ha : 0<a := by dsimp [a]; positivity
  have hac : a * ((n+1:ℕ):ℝ)=c := div_mul_cancel₀ _ (by positivity)
  let s : Fin (n+1)→ℝ := fun i => a*((i:ℕ):ℝ)
  refine ⟨s,?_,?_⟩
  · intro i j he
    apply Fin.ext
    exact Nat.cast_injective (mul_left_cancel₀ ha.ne' he)
  · intro i
    have hi : ((i:ℕ):ℝ)<((n+1:ℕ):ℝ) := Nat.cast_lt.mpr i.isLt
    have hu := (mul_lt_mul_iff_right₀ ha).mpr hi
    rw [hac] at hu
    exact ⟨(neg_lt_zero.mpr hc).trans_le (mul_nonneg ha.le (Nat.cast_nonneg _)),hu⟩

omit [BorelSpace B] in
/-- The measured mass, not a model integral with supplied
coefficients, is the nonnegative degree-≤n polynomial
value on the retained clock window. -/
theorem actual_book_compact_chart_reduced_mass_polynomial (hc : 0<c)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβ : β.IsSmooth)
    (b : B) (A K : Set E) (hAm : MeasurableSet A)
    (hAK : A⊆K) (hK : IsCompact K) (hKt : K⊆(chartAt E b).target)
    (wred : I→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ)•β)
    (ηred : ∀ t, LiouvilleMeasure (n:=n) (wred t)) :
    ∃ P : ℝ[X], P.natDegree≤n ∧ ∀ t : I, 0≤P.eval t.1 ∧
      (ηred t).measure ((chartAt E b).symm '' A)=ENNReal.ofReal (P.eval t.1) := by
  let μ : Measure E := (volume : Measure E).restrict A
  let q : E→ℝ[X] := bookNativeChartReducedDensityPolynomial (n:=n) omega β b
  let f : ℝ→E→ℝ := fun t y => bookReducedAffineChartCoefficient (n:=n) omega β b (y,t)
  have hDeg : ∀ᵐ y ∂μ, (q y).natDegree≤n :=
    Filter.Eventually.of_forall (book_native_chart_reduced_density_polynomial_degree omega β b)
  obtain ⟨s,hs,hsi⟩ := actual_compact_clock_samples (n:=n) hc
  have hAE : ∀ᵐ y ∂μ, y∈A := ae_restrict_mem hAm
  have hEq (t : ℝ) (ht : t∈I) : (fun y => (q y).eval t)=ᵐ[μ] f t := by
    filter_upwards [hAE] with y hy
    exact (actual_book_reduced_chart_density_eq_polynomial hc omega β b y (hKt (hAK hy)) wred hred t ht).symm
  have hInt (t : ℝ) : Integrable (f t) μ := by
    let T : Set (E×ℝ) := (chartAt E b).target ×ˢ (univ:Set ℝ)
    have hf : ContinuousOn (fun p : E×ℝ => bookReducedAffineChartCoefficient (n:=n) omega β b p) T :=
      book_reduced_affine_chart_coefficient_continuous_on omega β hω hβ b
    have hMaps : MapsTo (fun y : E => (y,t)) K T := fun y hy => ⟨hKt hy,mem_univ _⟩
    have hFK : ContinuousOn (f t) K :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn hMaps
    exact (hFK.integrableOn_compact hK).mono_set hAK
  obtain ⟨P,hPD,HP⟩ := actual_integral_polynomial_from_samples μ q hDeg s hs
    (fun j => (hInt (s j)).congr (hEq (s j) (hsi j)).symm)
  refine ⟨P,hPD,fun t => ?_⟩
  have hPos : 0≤ᵐ[μ] f t.1 := by
    exact Eventually.of_forall (fun y => Real.sqrt_nonneg _)
  have hIP : (∫ y, f t.1 y ∂μ)=P.eval t.1 :=
    (integral_congr_ae (hEq t.1 t.2).symm).trans (HP t.1).2
  refine ⟨hIP ▸ integral_nonneg_of_ae hPos,?_⟩
  rw [(ηred t).local_density b A hAm (hAK.trans hKt),←hIP,
    ofReal_integral_eq_lintegral_ofReal (hInt t.1) hPos]
  apply setLIntegral_congr_fun hAm
  intro y _
  change ENNReal.ofReal (liouvilleDensity (wred t) b y)=
    ENNReal.ofReal (bookReducedAffineChartCoefficient (n:=n) omega β b (y,t.1))
  rw [book_reduced_affine_chart_coefficient_eq_liouville omega β b (y,t.1) (wred t) (hred t)]

#print axioms actual_book_compact_chart_reduced_mass_polynomial
end CannasHarness.Smooth.Ch30BookCircle
