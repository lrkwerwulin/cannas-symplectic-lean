import CannasHarness.Chapter30ActualFiniteKernelWholePushforwardAC

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30DirectRegularSource
open CannasHarness.Smooth.Ch30ActualAffineSupport
open CannasHarness.Smooth.Ch30FiniteCyclicNull
open CannasHarness.Chapter29StandardCircleProductManifold
namespace RawCh30FiniteCyclicWholeAC

section Native
variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel I
local notation "T" => (I→Circle)
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IDual" => 𝓘(ℝ,TD)
local instance rawStockAtlas : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

theorem raw_original_point_critical_iff_actual_lattice_circle_fixes
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    (¬ Surjective (mfderiv IE IDual μ p : E→L[ℝ]TD)) ↔
      ∃ k : I→ℤ, k≠0 ∧ ∀ z : Circle, ψ.action (fun i => z^(k i)) p=p :=
  actual_stock_moment_rankloss_iff_whole_lattice_circle_fixed ψ w μ hμ p

variable [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I →L[ℝ] ℝ)]
  [BorelSpace (CircleProductModel I →L[ℝ] ℝ)]

/-- Literal local-density premise and original entire measure; no
given critical-null, freeness, quotient, or regular-value window. -/
theorem raw_original_all_target_ac_iff_literal_group_fixer_set_finite
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (hη : η≠0) (κ : Measure E) [Measure.IsAddHaarMeasure κ] (ρ : M→E→ℝ≥0∞)
    (hρ : ∀ p : M, ∀ S : Set E, MeasurableSet S → S⊆(chartAt E p).target →
      η ((chartAt E p).symm '' S) = ∫⁻ x in S, ρ p x ∂κ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    Measure.map μ η ≪ ν ↔ {g : T | ∀ p : M, ψ.action g p=p}.Finite := by
  rw [←actual_global_smooth_action_kernel_carrier ψ,←Set.finite_coe_iff]
  exact actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_of_local_density
    ψ w μ hμ η hη κ ρ hρ ν
end Native

section Calibrations
def rawReflection : ℝ → ℝ := fun x => -x

theorem raw_actual_reflection_has_null_fixed_set :
    (volume : Measure ℝ) {x : ℝ | rawReflection x=x}=0 := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ rawReflection :=
    (contDiff_neg : ContDiff ℝ ∞ rawReflection).contMDiff
  have hh : rawReflection^[2]=id := by
    funext x
    change -(-x)=x
    exact neg_neg x
  have hm : ∃ q : ℝ,rawReflection q≠q := ⟨1,by norm_num [rawReflection]⟩
  have hc : NativeChartHaarAC (volume:Measure ℝ) (volume:Measure ℝ) := by
    intro p U _hm _hU h
    rw [chartAt_self_eq]
    change (volume:Measure ℝ) (id '' U)=0
    rwa [image_id]
  exact actual_nontrivial_finite_cyclic_fixed_haar_null rawReflection hs 2 (by decide) hh hm
    volume volume hc

/-- A genuinely nonidentity witness in the literal stock torus;
its square has the exact half-turn coordinate, not just some
abstract nonzero derivative. -/
theorem raw_stock_two_column_eighth_turn_nonidentity_periodic :
    let a := actualRationalLatticeTurn (fun _ : Fin 1 => (2:ℤ)) (1/8)
    a^8=1 ∧ (a^2) 0=Circle.exp Real.pi ∧ a≠1 := by
  let k : Fin 1→ℤ := fun _ => 2
  let a := actualRationalLatticeTurn k (1/8)
  have hP : a^8=1 := by
    funext i
    change (Circle.exp (2*Real.pi*((((1/8:ℚ):ℝ))*((2:ℤ):ℝ))))^8=(1:Circle)
    rw [←Circle.exp_natCast_mul]
    have h : (8:ℝ)*(2*Real.pi*((((1/8:ℚ):ℝ))*((2:ℤ):ℝ)))=2*Real.pi*((2:ℤ):ℝ) := by
      norm_num
      ring
    exact (congrArg Circle.exp h).trans (Circle.exp_two_pi_mul_int (2:ℤ))
  have hQ : (a^2) 0=Circle.exp Real.pi := by
    change (Circle.exp (2*Real.pi*((((1/8:ℚ):ℝ))*((2:ℤ):ℝ))))^2=Circle.exp Real.pi
    rw [←Circle.exp_natCast_mul]
    congr 1
    norm_num
    ring
  refine ⟨hP,hQ,?_⟩
  intro h
  have ha : a=1 := h
  have hc : (a^2) 0=(1:Circle) := by rw [ha,one_pow]; rfl
  exact Circle.exp_pi_ne_one (hQ.symm.trans hc)
end Calibrations

#print axioms raw_original_point_critical_iff_actual_lattice_circle_fixes
#print axioms raw_original_all_target_ac_iff_literal_group_fixer_set_finite
#print axioms raw_actual_reflection_has_null_fixed_set
#print axioms raw_stock_two_column_eighth_turn_nonidentity_periodic
end RawCh30FiniteCyclicWholeAC
