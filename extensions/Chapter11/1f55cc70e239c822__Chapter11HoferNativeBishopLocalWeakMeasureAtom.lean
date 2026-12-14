import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthShrinkingArcContactAction

/-! Concentration in shrinking sets yields a point atom for a *given* weak
limit of finite measures. This does not infer a weak limit from a single
bound, nor any bound of a small arc from finiteness of its total mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

/-- Literal weak tests on nonnegative continuous real functions bounded
by one. The affine normalization of a bounded continuous real test is
such a test. The notion is only used for finite measures. -/
def nativeHoferCircleActionWeakLimit {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    (μ : ℕ→Measure P) (ν : Measure P) : Prop :=
  ∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
    Tendsto (fun n=>∫ x,f x ∂(μ n)) atTop (𝓝 (∫ x,f x ∂ν))

theorem native_hofer_weak_limit_boundary_atom_of_shrinking_mass
    {P : Type*} [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : ℕ→Measure P) (ν : Measure P) (p : P) (C : ℕ→Set P) (m : ℝ≥0∞)
    (hμ : ∀ n,IsFiniteMeasure (μ n)) [IsFiniteMeasure ν]
    (hW : nativeHoferCircleActionWeakLimit μ ν)
    (hSmall : ∀ δ>0,∀ᶠ n in atTop,C n⊆closedBall p δ)
    (hMass : ∀ᶠ n in atTop,m≤μ n (C n)) :
    m≤ν {p} := by
  have hB (δ : ℝ) (hδ : 0<δ) : m≤ν (closedBall p δ) := by
    let f : P→ℝ := fun x=>max 0 (min 1 (2-2*(dist x p/δ)))
    let D := closedBall p (δ/2)
    let U := closedBall p δ
    have hfc : Continuous f :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul ((continuous_id.dist continuous_const).div_const _))))
    have h0 (x : P) : 0≤f x := le_max_left _ _
    have h1 (x : P) : f x≤1 := max_le (by norm_num) (min_le_left _ _)
    have hEq (x : P) (hx : x∈D) : f x=1 := by
      have h : dist x p/δ≤1/2 := (div_le_iff₀ hδ).mpr (by
        have hl : dist x p≤δ/2 := hx
        linarith)
      dsimp [f]
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    have hZ (x : P) (hx : x∉U) : f x=0 := by
      have h : 1<dist x p/δ := (lt_div_iff₀ hδ).mpr (by
        simpa only [one_mul] using (lt_of_not_ge hx : δ<dist x p))
      dsimp [f]
      rw [max_eq_left]
      exact (min_le_right _ _).trans (by linarith)
    have hI (ξ : Measure P) [IsFiniteMeasure ξ] : Integrable f ξ :=
      (integrable_const (1:ℝ)).mono' hfc.aestronglyMeasurable
        (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x))
    have hLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hW f hfc h0 h1)
    have hL : Tendsto (fun n=>∫⁻ x,ENNReal.ofReal (f x) ∂(μ n)) atTop
        (𝓝 (∫⁻ x,ENNReal.ofReal (f x) ∂ν)) := by
      have hN (n : ℕ) :
          ENNReal.ofReal (∫ x,f x ∂(μ n)) =∫⁻ x,ENNReal.ofReal (f x) ∂(μ n) := by
        letI := hμ n
        exact ofReal_integral_eq_lintegral_ofReal (hI (μ n)) (Eventually.of_forall h0)
      rw [←ofReal_integral_eq_lintegral_ofReal (hI ν) (Eventually.of_forall h0)]
      exact hLim.congr hN
    have hlo (ξ : Measure P) : ξ D≤∫⁻ x,ENNReal.ofReal (f x) ∂ξ := by
      rw [←lintegral_indicator_one measurableSet_closedBall]
      apply lintegral_mono
      intro x
      by_cases hx : x∈D
      · rw [indicator_of_mem hx]
        change (1:ℝ≥0∞)≤ENNReal.ofReal (f x)
        rw [hEq x hx,ENNReal.ofReal_one]
      · rw [indicator_of_notMem hx]
        exact bot_le
    have hhi : (∫⁻ x,ENNReal.ofReal (f x) ∂ν)≤ν U := by
      rw [←lintegral_indicator_one measurableSet_closedBall]
      apply lintegral_mono
      intro x
      by_cases hx : x∈U
      · rw [indicator_of_mem hx]
        exact (ENNReal.ofReal_le_ofReal (h1 x)).trans_eq ENNReal.ofReal_one
      · rw [indicator_of_notMem hx]
        change ENNReal.ofReal (f x)≤0
        rw [hZ x hx,ENNReal.ofReal_zero]
    refine (ge_of_tendsto hL ?_).trans hhi
    filter_upwards [hSmall (δ/2) (half_pos hδ),hMass] with n hn hn'
    exact (hn'.trans (measure_mono hn)).trans (hlo (μ n))
  let ρ := fun n : ℕ=>(1:ℝ)/((n:ℝ)+1)
  let C₀ := fun n=>closedBall p (ρ n)
  have hρ0 (n : ℕ) : 0<ρ n := by dsimp [ρ]; positivity
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Antitone C₀ := by
    intro i j hij
    apply closedBall_subset_closedBall
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hInter : (⋂ n,C₀ n)={p} := by
    ext x
    constructor
    · intro hx
      have hD := ge_of_tendsto hρ (Eventually.of_forall fun n=>
        (show dist x p≤ρ n from mem_iInter.mp hx n))
      exact mem_singleton_iff.mpr (dist_le_zero.mp hD)
    · rintro (rfl : x=p)
      exact mem_iInter.mpr (fun n=>mem_closedBall_self (hρ0 n).le)
  have hTL := tendsto_measure_iInter_atTop (μ:=ν)
    (fun n=>(show MeasurableSet (C₀ n) from measurableSet_closedBall).nullMeasurableSet)
    hA ⟨0,measure_ne_top ν _⟩
  rw [←hInter]
  exact ge_of_tendsto hTL (Eventually.of_forall (fun n=>hB (ρ n) (hρ0 n)))

#print axioms native_hofer_weak_limit_boundary_atom_of_shrinking_mass
end CannasHarness.Smooth.Ch11HoferNativeBubble

