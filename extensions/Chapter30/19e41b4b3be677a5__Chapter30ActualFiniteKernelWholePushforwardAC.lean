import CannasHarness.Chapter30ActualFiniteCyclicFixedNull
import CannasHarness.Chapter30ActualRationalTorusCriticalCensus
import CannasHarness.Chapter30ActualRegularSourcePushforwardAC
import CannasHarness.Chapter30ActualFiniteKernelMomentSupport

/-! The original full moment pushforward AC criterion, with true
critical-source nullity proved by a countable finite cyclic census.
Not the original whole ambient polynomial-density claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCyclicNull
open Ch30DirectRegularSource Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

section Iteration
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

theorem actual_smooth_action_iterate_eq_action_pow (ψ : SmoothAction D G E M) (g : G) (n : ℕ) :
    (fun p => ψ.action g p)^[n] = fun p => ψ.action (g^n) p := by
  induction n with
  | zero => funext p; simp [ψ.one]
  | succ n ih =>
    funext p
    rw [Function.iterate_succ_apply,ih,pow_succ,ψ.mul]
end Iteration

variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
local notation "T" => (I→Circle)
local notation "D" => CircleProductModel I
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,D)
local notation "IDual" => 𝓘(ℝ,TD)
local instance cyclicWholeStockAtlas : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

/-- The actual CRITICAL SOURCE really has zero original measure
when the global kernel is finite, without freeness, an assumed
critical-volume lemma, or a replay of the prior Haar-Bochner chain. -/
theorem actual_stock_finite_kernel_critical_source_null_via_finite_cycles
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) (hFin : Finite (actualGlobalSmoothActionKernel ψ)) :
    η {p | ¬Surjective (mfderiv IE IDual μ p : E→L[ℝ]TD)}=0 := by
  let J := actualRationalCriticalCensusIndex ψ
  have hNull (a : J) : η {p | ψ.action (actualRationalLatticeTurn a.1.1 a.1.2) p=p}=0 := by
    let q : ℚ := a.1.2
    let g : T := actualRationalLatticeTurn a.1.1 q
    let σ : M→M := fun p => ψ.action g p
    have hMove : ∃ p,σ p≠p := by
      by_contra! hN
      exact a.2 ((actual_mem_global_smooth_action_kernel ψ g).mpr hN)
    have hPow : g^q.den=1 := actual_rational_lattice_turn_pow_denominator a.1.1 q
    have hσ : ContMDiff IE IE ∞ σ := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hIter : σ^[q.den]=id := by
      change (fun p => ψ.action g p)^[q.den]=id
      rw [actual_smooth_action_iterate_eq_action_pow ψ g q.den,hPow]
      exact funext ψ.one
    exact actual_nontrivial_finite_cyclic_fixed_haar_null σ hσ q.den q.den_pos hIter hMove η κ hη
  exact measure_mono_null
    (actual_stock_critical_source_subset_rational_periodic_fixers ψ w μ hμ hFin)
    (measure_iUnion_null hNull)

variable [BorelSpace M] [MeasurableSpace (CircleProductModel I →L[ℝ] ℝ)]
  [BorelSpace (CircleProductModel I →L[ℝ] ℝ)]

/-- No critical part is thrown away: first prove that its actual
original source mass vanishes, then identify the WHOLE pushforward
with the already proved regular-source part and use its AC. -/
theorem actual_stock_finite_kernel_whole_moment_pushforward_ac_via_finite_cycles
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ] (hη : NativeChartHaarAC η κ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν]
    (hFin : Finite (actualGlobalSmoothActionKernel ψ)) :
    Measure.map μ η ≪ ν := by
  let R := actualNativeRegularSource (E:=E) μ
  have h0 : η Rᶜ=0 :=
    actual_stock_finite_kernel_critical_source_null_via_finite_cycles ψ w μ hμ η κ hη hFin
  have he := actual_native_regular_critical_pushforward_add μ hμ.smooth η
  change Measure.map μ η=Measure.map μ (η.restrict R)+Measure.map μ (η.restrict Rᶜ) at he
  rw [Measure.restrict_eq_zero.mpr h0,Measure.map_zero,add_zero] at he
  rw [he]
  exact actual_native_regular_source_pushforward_ac μ hμ.smooth η κ hη ν

variable [Nonempty M]

/-- Sharp original ambient absolute-continuity condition for a
nonzero original chart-Haar-AC source on a connected native
Hamiltonian manifold with the actual compact stock torus action. -/
theorem actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_via_cycles
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (hNonzero : η≠0) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    Measure.map μ η ≪ ν ↔ Finite (actualGlobalSmoothActionKernel ψ) :=
  ⟨actual_stock_ambient_ac_requires_finite_kernel ψ w μ hμ η hNonzero ν,
    actual_stock_finite_kernel_whole_moment_pushforward_ac_via_finite_cycles ψ w μ hμ η κ hη ν⟩

/-- The same exact original measure, directly from the literal
local volume-density identity in the original charts. This does
not invoke a reconstructed Liouville-measure package. -/
theorem actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_of_local_density
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (hNonzero : η≠0) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (ρ : M → E → ℝ≥0∞)
    (hρ : ∀ p : M, ∀ S : Set E, MeasurableSet S → S⊆(chartAt E p).target →
      η ((chartAt E p).symm '' S) = ∫⁻ y in S, ρ p y ∂κ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    Measure.map μ η ≪ ν ↔ Finite (actualGlobalSmoothActionKernel ψ) :=
  actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_via_cycles ψ w μ hμ η hNonzero κ
    (actual_native_chart_haar_ac_of_local_density η κ ρ hρ) ν

#print axioms actual_smooth_action_iterate_eq_action_pow
#print axioms actual_stock_finite_kernel_critical_source_null_via_finite_cycles
#print axioms actual_stock_finite_kernel_whole_moment_pushforward_ac_via_finite_cycles
#print axioms actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_via_cycles
#print axioms actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_of_local_density
end CannasHarness.Smooth.Ch30FiniteCyclicNull
