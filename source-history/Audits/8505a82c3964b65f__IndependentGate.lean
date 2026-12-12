import CannasHarness.Chapter30ActualFiniteKernelMomentSupport

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualAffineSupport
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
namespace RawCh30FiniteKernel

section Original
variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I → Circle)
local notation "D" => CircleProductModel I
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)
local instance stockAtlas : ChartedSpace (CircleProductModel I) (I → Circle) :=
  standardCircleProductChartedSpace I

theorem raw_literal_global_fixer_set_finite_iff_native_orbit_jets
    (ψ : SmoothAction D T E M) :
    {g : T | ∀ p : M, ψ.action g p=p}.Finite ↔
      ∀ X : D, (∀ p : M, (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E)
        (fun g : T => ψ.action g p) 1 : D →L[ℝ] E) X=0) → X=0 := by
  constructor
  · intro h X hX
    have hFin : (actualGlobalSmoothActionKernel ψ : Set T).Finite := by
      rw [actual_global_smooth_action_kernel_carrier]
      exact h
    have hK := actual_stock_finite_kernel_has_zero_common_jet ψ hFin.to_subtype
    have hv : X ∈ actualCommonInfinitesimalStabilizer ψ :=
      (actual_mem_common_infinitesimal_stabilizer ψ X).mpr hX
    rwa [hK, Submodule.mem_bot] at hv
  · intro h
    have hK : actualCommonInfinitesimalStabilizer ψ = ⊥ := by
      refine le_antisymm (fun X hX => ?_) bot_le
      rw [Submodule.mem_bot]
      exact h X ((actual_mem_common_infinitesimal_stabilizer ψ X).mp hX)
    have hFin : (actualGlobalSmoothActionKernel ψ : Set T).Finite :=
      Set.finite_coe_iff.mp ((actual_stock_finite_global_kernel_iff_zero_common_jet ψ).mpr hK)
    simpa only [actual_global_smooth_action_kernel_carrier] using hFin

theorem raw_literal_old_integer_circle_hypothesis_iff_finite
    (ψ : SmoothAction D T E M) :
    {g : T | ∀ p : M, ψ.action g p=p}.Finite ↔
      ∀ k : I → ℤ, k≠0 → ∃ (p : M) (z : Fin 1 → Circle),
        ψ.action (integerTorusHom (fun i (_ : Fin 1) => k i) z) p≠p := by
  rw [←actual_global_smooth_action_kernel_carrier ψ, ←Set.finite_coe_iff]
  exact actual_stock_finite_global_kernel_iff_integer_circle_moves ψ

variable [FiniteDimensional ℝ E] [PreconnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I →L[ℝ] ℝ)]
  [BorelSpace (CircleProductModel I →L[ℝ] ℝ)]

theorem raw_original_proper_pushforward_support_and_finite_kernel
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ)
    (η : Measure M) [η.IsOpenPosMeasure] :
    ({a : TD | ∀ U : Set TD, IsOpen U → a∈U → 0<(Measure.map μ η) U} = range μ) ∧
    ({g : T | ∀ p : M, ψ.action g p=p}.Finite ↔
      ∀ A : AffineSubspace ℝ TD, A≠⊤ → 0<(Measure.map μ η) (A : Set TD)ᶜ) := by
  refine ⟨Set.ext (actual_proper_pushforward_positive_neighborhood_iff_mem_range μ hP η),?_⟩
  rw [←actual_global_smooth_action_kernel_carrier ψ, ←Set.finite_coe_iff]
  exact actual_stock_finite_kernel_iff_no_proper_affine_measure_carrier ψ w μ hμ η

theorem raw_original_ambient_absolute_continuity_requires_literal_finite_fixers
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ)
    (η : Measure M) (hη : η≠0) (lam : Measure TD) [Measure.IsAddHaarMeasure lam]
    (hAC : Measure.map μ η ≪ lam) :
    {g : T | ∀ p : M, ψ.action g p=p}.Finite := by
  rw [←actual_global_smooth_action_kernel_carrier ψ, ←Set.finite_coe_iff]
  exact actual_stock_ambient_ac_requires_finite_kernel ψ w μ hμ η hη lam hAC
end Original

section Calibration
local notation "G" => (Fin 1 → Circle)
local notation "B" => CircleProductModel (Fin 1)
local notation "IB" => 𝓘(ℝ,B)
local instance circleAtlas : ChartedSpace B G := standardCircleProductChartedSpace (Fin 1)
local instance circleLie : LieGroup IB ∞ G := standardCircleProductLieGroup (Fin 1)

def squareAction : SmoothAction B G B G where
  action g p := g^2 * p
  one p := by simp
  mul g h p := by rw [mul_pow, mul_assoc]
  smooth := (contMDiff_fst.pow 2).mul contMDiff_snd

def halfTurn : G := fun _ => -(1 : Circle)

theorem raw_square_action_kernel_is_exactly_two_distinct_elements :
    {g : G | ∀ p : G, squareAction.action g p=p} = {1,halfTurn} ∧ halfTurn ≠ 1 := by
  have hh : halfTurn ^ 2 = (1 : G) := by
    funext i
    apply Circle.coe_injective
    change (((-(1 : Circle))^2 : Circle):ℂ) = ((1 : Circle):ℂ)
    simp
  have hn : halfTurn ≠ 1 := fun h => Circle.neg_ne_self (1 : Circle) (congrFun h 0)
  refine ⟨?_,hn⟩
  ext g
  change (∀ p : G, g^2 * p=p) ↔ g∈({1,halfTurn} : Set G)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hg : g^2 = (1 : G) := by simpa only [mul_one] using h 1
    have h0 : (g 0)^2 = (1 : Circle) := congrFun hg 0
    have hC : (((g 0) : ℂ)^2) = (1 : ℂ)^2 := by
      simpa only [Circle.coe_pow, Circle.coe_one, one_pow] using congrArg (fun z : Circle => (z : ℂ)) h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC with h | h
    · exact Or.inl (funext (fun j => by fin_cases j; exact Circle.coe_injective h))
    · exact Or.inr (funext (fun j => by fin_cases j; exact Circle.coe_injective h))
  · rintro (rfl | rfl) p
    · simp
    · rw [hh, one_mul]

/-- A native, genuinely ineffective square action still has zero
common infinitesimal kernel. This is an action-level test, not a
Hamiltonian-pushforward example. -/
theorem raw_square_action_finite_but_not_effective :
    actualCommonInfinitesimalStabilizer squareAction=⊥ ∧
      (∃ g : G, g≠1 ∧ ∀ p : G, squareAction.action g p=p) := by
  obtain ⟨hK,hne⟩ := raw_square_action_kernel_is_exactly_two_distinct_elements
  have hf : (actualGlobalSmoothActionKernel squareAction : Set G).Finite := by
    rw [actual_global_smooth_action_kernel_carrier, hK]
    exact (Set.finite_singleton halfTurn).insert 1
  refine ⟨actual_stock_finite_kernel_has_zero_common_jet squareAction hf.to_subtype, ?_⟩
  have hm : halfTurn ∈ ({1,halfTurn}:Set G) := by simp
  have hm' : halfTurn ∈ {g : G | ∀ p : G, squareAction.action g p=p} := by
    rw [hK]
    exact hm
  exact ⟨halfTurn,hne,hm'⟩
end Calibration

#print axioms raw_literal_global_fixer_set_finite_iff_native_orbit_jets
#print axioms raw_literal_old_integer_circle_hypothesis_iff_finite
#print axioms raw_original_proper_pushforward_support_and_finite_kernel
#print axioms raw_original_ambient_absolute_continuity_requires_literal_finite_fixers
#print axioms raw_square_action_kernel_is_exactly_two_distinct_elements
#print axioms raw_square_action_finite_but_not_effective
end RawCh30FiniteKernel
