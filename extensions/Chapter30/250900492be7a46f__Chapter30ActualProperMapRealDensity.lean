import CannasHarness.Chapter30ActualLiouvilleLocallyFinite
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! Real nonnegative Radon–Nikodym density for the actual proper
Liouville pushforward. Use the already-cached Lebesgue decomposition
and finite-a.e. genuine derivative, without presupposing a density.
Exact Borel identity and finite Bochner integral on compact sets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

section Abstract
variable {F : Type*} [MeasurableSpace F]

/-- For genuine σ-finite AC measures an everywhere-real nonnegative
density is the finite-a.e. derivative converted to ℝ. -/
theorem actual_nonnegative_real_density_of_absolutelyContinuous
    (μ ν : Measure F) [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    ∃ f : F→ℝ, Measurable f ∧ (∀ x, 0≤f x) ∧
      μ=ν.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let f : F→ℝ := fun x => (μ.rnDeriv ν x).toReal
  refine ⟨f,(Measure.measurable_rnDeriv μ ν).ennreal_toReal,fun x => ENNReal.toReal_nonneg,?_⟩
  have hAE : (fun x => ENNReal.ofReal (f x))=ᵐ[ν] μ.rnDeriv ν := by
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hZero : μ.singularPart ν=0 := (Measure.singularPart_eq_zero μ ν).mpr h
  calc
    μ=ν.withDensity (μ.rnDeriv ν) := by
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add μ ν,hZero,zero_add]
    _=ν.withDensity (fun x => ENNReal.ofReal (f x)) :=
      withDensity_congr_ae hAE.symm
end Abstract

variable {n : ℕ} {M F : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
local notation "E" => RealCoordinates (2*n)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- True properness and actual finite-on-compact original Liouville
patches give a finite-on-compacts pushforward, hence σ-finite in
the actual finite-dimensional target. -/
theorem actual_proper_liouville_map_finite_on_compacts
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (f : M→F) (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (duistermaatHeckmanMeasure η f) := by
  letI := actual_book_liouvilleMeasure_locallyFinite w η
  refine ⟨fun K hK => ?_⟩
  change Measure.map f η.measure K<⊤
  rw [Measure.map_apply hf.continuous.measurable hK.isClosed.measurableSet]
  exact (hf.isCompact_preimage hK).measure_lt_top

/-- The exact all-Borel nonnegative integral and real-integral
identity on any genuine finite-mass Borel set, for any proper
original moment with verified absolute continuity. -/
theorem actual_proper_liouville_pushforward_has_real_density
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (f : M→F) (hf : IsProperMap f)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (hAC : duistermaatHeckmanMeasure η f ≪ ν) :
    let μ := duistermaatHeckmanMeasure η f
    ∃ d : F→ℝ, Measurable d ∧ (∀ x, 0≤d x) ∧
      μ=ν.withDensity (fun x => ENNReal.ofReal (d x)) ∧
      (∀ K : Set F, MeasurableSet K → μ K=∫⁻ x in K, ENNReal.ofReal (d x) ∂ν) ∧
      (∀ K : Set F, MeasurableSet K → μ K<⊤ →
        IntegrableOn d K ν ∧ (μ K).toReal=∫ x in K,d x ∂ν) := by
  let μ := duistermaatHeckmanMeasure η f
  letI : IsFiniteMeasureOnCompacts μ := actual_proper_liouville_map_finite_on_compacts w η f hf
  obtain ⟨d,hd,hn,hEq⟩ := actual_nonnegative_real_density_of_absolutelyContinuous μ ν hAC
  have hBorel (K : Set F) (hK : MeasurableSet K) :
      μ K=∫⁻ x in K, ENNReal.ofReal (d x) ∂ν := by rw [hEq,withDensity_apply _ hK]
  refine ⟨d,hd,hn,hEq,hBorel,fun K hK hFin => ?_⟩
  have hNN : 0≤ᵐ[ν.restrict K] d := Filter.Eventually.of_forall hn
  have hdF : HasFiniteIntegral d (ν.restrict K) :=
    (hasFiniteIntegral_iff_ofReal hNN).mpr ((hBorel K hK) ▸ hFin)
  have hInt : IntegrableOn d K ν := ⟨hd.aestronglyMeasurable,hdF⟩
  refine ⟨hInt,?_⟩
  exact (congrArg ENNReal.toReal (hBorel K hK)).trans
    (integral_eq_lintegral_of_nonneg_ae hNN hInt.1).symm

#print axioms actual_nonnegative_real_density_of_absolutelyContinuous
#print axioms actual_proper_liouville_map_finite_on_compacts
#print axioms actual_proper_liouville_pushforward_has_real_density
end CannasHarness.Smooth.Ch30BookCircle
