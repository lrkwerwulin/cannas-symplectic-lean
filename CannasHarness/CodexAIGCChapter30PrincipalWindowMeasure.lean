import CannasHarness.CodexAIGCChapter30SymplecticReferenceDensity

/-! Cannas da Silva §30.3, physical 203 / printed 195, b015–017.
Actual Liouville mass on a smooth product-coordinate window once the
coordinate coefficient is identified. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch30LocalDHDensity

/-- Tonelli in period-one coordinates with an arbitrary measurable window
in the remaining coordinates. Endpoints are not included here. -/
theorem periodWindow_lintegral {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] (f : A → ℝ≥0∞) (hf : Measurable f) (S : Set A)
    (J : Set ℝ) :
    (∫⁻ z in S ×ˢ J, f z.1 ∂ν.prod volume) =
      (∫⁻ x in S, f x ∂ν) * volume J := by
  rw [← Measure.prod_restrict]
  simpa using (lintegral_prod_mul (μ := ν.restrict S) (ν := volume.restrict J)
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable)

section PuncturedPeriod
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
    [LieGroup 𝓘(ℝ,ℝ) ∞ G]

/-- The genuine period-one circle parameter makes one injective turn on the
open unit interval, and misses exactly the identity. No assertion about its
smooth inverse is part of this result. -/
theorem periodOne_bijOn_punctured (period : PeriodOneCircleCoordinates G) :
    Set.BijOn (fun t : ℝ => period.exponential (Multiplicative.ofAdd t))
      (Ioo (0:ℝ) 1) ({1} : Set G)ᶜ := by
  let f := fun t : ℝ => period.exponential (Multiplicative.ofAdd t)
  change Set.BijOn f _ _
  have hadd (a b : ℝ) : f (a+b) = f a * f b := period.exponential.map_mul _ _
  have hzero : f 0 = 1 := period.exponential.map_one
  have hker (a : ℝ) : f a = 1 ↔ ∃ j : ℤ, (j : ℝ) = a := period.kernel_int a
  have hnone (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : f t ≠ 1 := by
    intro he
    obtain ⟨j,hj⟩ := (hker _).mp he
    have h0 : (0:ℤ) < j := by exact_mod_cast hj ▸ ht.1
    have h1 : j < (1:ℤ) := by exact_mod_cast hj ▸ ht.2
    omega
  refine ⟨fun t ht => hnone t ht, ?_, ?_⟩
  · intro x hx y hy hxy
    have hk : f (x-y) = 1 := by
      have h := hadd (x-y) y
      rw [sub_add_cancel,hxy] at h
      apply mul_right_cancel (b := f y)
      simpa only [one_mul] using h.symm
    obtain ⟨j,hj⟩ := (hker _).mp hk
    have hlo : (-1:ℝ) < (j:ℝ) := by rw [hj]; linarith [hx.1,hy.2]
    have hhi : (j:ℝ) < (1:ℝ) := by rw [hj]; linarith [hx.2,hy.1]
    have h0 : (-1:ℤ) < j := by exact_mod_cast hlo
    have h1 : j < (1:ℤ) := by exact_mod_cast hhi
    have hz : j = 0 := by omega
    rw [hz,Int.cast_zero] at hj
    linarith
  · intro g hg
    obtain ⟨a,ha⟩ := period.onto g
    let t : ℝ := a.toAdd
    have ht : f t = g := ha
    have hi : f (⌊t⌋ : ℝ) = 1 := (hker _).mpr ⟨_,rfl⟩
    have hf : f (Int.fract t) = g := by
      simpa only [Int.fract_add_floor,hi,mul_one,ht] using (hadd (Int.fract t) (⌊t⌋:ℝ)).symm
    have hz : 0 < Int.fract t := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
      intro he
      have hn : g ≠ 1 := hg
      exact hn (by simpa only [← he,hzero] using hf.symm)
    exact ⟨Int.fract t,⟨hz,Int.fract_lt_one _⟩,hf⟩

end PuncturedPeriod

section Actual
variable {m : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (RealCoordinates (2*m)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)
private def windowFrame (m : ℕ) := (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis

/-- Actual bundled Liouville measure over a product-coordinate window. The
hypotheses explicitly supply the smooth geometric chart, a volume-preserving
coordinate splitting, and its signed coefficient after taking absolute value.
There is no assumed factorization of the Liouville measure. -/
theorem liouvilleMeasure_productWindow
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n := m) w) (p : M)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (q : V ≃ᵐ A × ℝ) (hq : MeasurePreserving q volume (ν.prod volume))
    (S : Set A) (hs : MeasurableSet S) (J : Set ℝ) (hj : MeasurableSet J)
    (hwin : q ⁻¹' (S ×ˢ J) ⊆ e.source ∩ e ⁻¹' (chartAt V p).source)
    (f : A → ℝ≥0∞) (hf : Measurable f)
    (hcoeff : ∀ v ∈ q ⁻¹' (S ×ˢ J), ENNReal.ofReal
      |nativeSignedTopCoefficient (windowFrame m) (Form.pullback e w.form v)| = f (q v).1) :
    η.measure (e '' (q ⁻¹' (S ×ˢ J))) =
      (∫⁻ x in S, f x ∂ν) * volume J := by
  have hT := hs.prod hj
  have hU := q.measurable hT
  rw [liouvilleMeasure_additionalChart_abs_normalized w η p e he he' _ hU hwin]
  calc
    _ = ∫⁻ v in q ⁻¹' (S ×ˢ J), f (q v).1 ∂volume :=
      setLIntegral_congr_fun hU hcoeff
    _ = ∫⁻ z in S ×ˢ J, f z.1 ∂ν.prod volume := by
      rw [← lintegral_indicator hU,← lintegral_indicator hT,hq.lintegral_map_equiv ((S ×ˢ J).indicator (fun z => f z.1)) q]
      congr 1
    _ = _ := periodWindow_lintegral ν f hf S J

/-- A whole punctured period-one coordinate turn carries exactly unit
angular mass on an actual product-coordinate window. -/
theorem liouvilleMeasure_periodOneWindow
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n := m) w) (p : M)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (q : V ≃ᵐ A × ℝ) (hq : MeasurePreserving q volume (ν.prod volume))
    (S : Set A) (hs : MeasurableSet S) (a : ℝ)
    (hwin : q ⁻¹' (S ×ˢ Ioo a (a+1)) ⊆ e.source ∩ e ⁻¹' (chartAt V p).source)
    (f : A → ℝ≥0∞) (hf : Measurable f)
    (hcoeff : ∀ v ∈ q ⁻¹' (S ×ˢ Ioo a (a+1)), ENNReal.ofReal
      |nativeSignedTopCoefficient (windowFrame m) (Form.pullback e w.form v)| = f (q v).1) :
    η.measure (e '' (q ⁻¹' (S ×ˢ Ioo a (a+1)))) = ∫⁻ x in S, f x ∂ν := by
  rw [liouvilleMeasure_productWindow w η p e he he' ν q hq S hs _ measurableSet_Ioo hwin f hf hcoeff,
    Real.volume_Ioo]
  simp

/-- The image of a coordinate cut has zero mass on each genuine chart
overlap, without a factorization/boundedness hypothesis on density. -/
theorem liouvilleMeasure_angularCut_zero
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n := m) w) (p : M)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (q : V ≃ᵐ A × ℝ) (hq : MeasurePreserving q volume (ν.prod volume))
    (S : Set A) (hs : MeasurableSet S) (a : ℝ)
    (hcut : q ⁻¹' (S ×ˢ {a}) ⊆ e.source ∩ e ⁻¹' (chartAt V p).source) :
    η.measure (e '' (q ⁻¹' (S ×ˢ {a}))) = 0 := by
  have hT := hs.prod (measurableSet_singleton a)
  have hU := q.measurable hT
  have hz : volume (q ⁻¹' (S ×ˢ {a})) = 0 := by
    rw [← Measure.map_apply q.measurable hT,hq.map_eq,Measure.prod_prod]
    simp
  rw [liouvilleMeasure_additionalChart_abs_normalized w η p e he he' _ hU hcut,
    Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]

end Actual
#print axioms periodWindow_lintegral
#print axioms periodOne_bijOn_punctured
#print axioms liouvilleMeasure_productWindow
#print axioms liouvilleMeasure_periodOneWindow
#print axioms liouvilleMeasure_angularCut_zero
end CannasHarness.Smooth.Ch30LocalDHDensity
