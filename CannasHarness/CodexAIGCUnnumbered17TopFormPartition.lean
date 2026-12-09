import CannasHarness.CodexAIGCUnnumbered17TopFormChartIntegral

/-! Cannas da Silva §17.1, PDF106:b007: integration of the actual top form
using finite subordinate scalar partitions and the oriented chart integral. -/
set_option autoImplicit false
noncomputable section

open Set MeasureTheory Module
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17TopFormPartition

open Ch17TopFormChartIntegral Ch17HodgeOverlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n k : ℕ}

/-- Pointwise multiplication of an actual form by a scalar function. -/
def weightForm (f : M → ℝ) (A : Form E M k) : Form E M k := fun x => f x • A x

theorem weightForm_inChart (f : M → ℝ) (A : Form E M k) (p : M) (y : E) :
    Form.inChart (weightForm f A) p y = f ((chartAt E p).symm y) • Form.inChart A p y := by
  ext u
  rfl

theorem topFormCoefficient_weight (b : Basis (Fin n) ℝ E) (f : M → ℝ) (A : Form E M n)
    (p : M) (y : E) :
    topFormCoefficient b (weightForm f A) p y =
      f ((chartAt E p).symm y) * topFormCoefficient b A p y := by
  unfold topFormCoefficient
  rw [weightForm_inChart]
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem weightForm_isSmooth (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (A : Form E M k) (hA : A.IsSmooth) : (weightForm f A).IsSmooth := by
  intro p
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have hf' := contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn he)
  exact (hf'.smul (hA p)).congr (fun y _ => weightForm_inChart f A p y)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem integrable_fullChart_of_compact_vanishing (b : Basis (Fin n) ℝ E)
    (A : Form E M n) (hA : A.IsSmooth) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source)
    (hzero : ∀ x ∉ K, A x = 0) :
    IntegrableOn (topFormCoefficient b A p) (chartAt E p).target μ := by
  let e := chartAt E p
  have hc' : IsCompact (e '' K) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hsub : e '' K ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hs hx)
  have hK := topFormChartIntegrable_compact μ b A hA p (e '' K) hc' hsub
  have hz : ∀ y ∈ e.target \ (e '' K), topFormCoefficient b A p y = 0 := by
    intro y hy
    have hs' : e.symm y ∉ K := fun hh => hy.2 ⟨e.symm y, hh, e.right_inv hy.1⟩
    unfold topFormCoefficient Form.inChart Form.pullback
    rw [hzero _ hs']
    rfl
  have hmm : MeasurableSet (e.target \ (e '' K)) :=
    e.open_target.measurableSet.diff hc'.isClosed.measurableSet
  have h0 : IntegrableOn (topFormCoefficient b A p) (e.target \ (e '' K)) μ :=
    (integrableOn_congr_fun hz hmm).mpr integrableOn_zero
  rw [← sdiff_union_of_subset hsub]
  exact h0.union hK

variable {ι : Type*} [Fintype ι]

/-- Finite cutoffs supported inside assigned charts. Nonnegativity is
not needed by the comparison theorem; actual smooth partitions of
unity provide such cutoffs with nonnegative weights. -/
structure FiniteChartCutoffs (ι E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] where
  center : ι → M
  weight : ι → M → ℝ
  smooth : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (weight i)
  compact : ∀ i, IsCompact (tsupport (weight i))
  subordinate : ∀ i, tsupport (weight i) ⊆ (chartAt E (center i)).source
  total : ∀ x, ∑ i, weight i x = 1

/-- The integral using a specified finite chart partition. -/
def finiteTopIntegral (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (P : FiniteChartCutoffs ι E M) : ℝ :=
  ∑ i, topFormChartIntegral μ b (weightForm (P.weight i) A) (P.center i)
    (chartAt E (P.center i)).target


omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem weightForm_eq_zero_of_not_tsupport (f : M → ℝ) (A : Form E M k)
    {x : M} (hx : x ∉ tsupport f) : weightForm f A x = 0 := by
  have h : f x = 0 := by
    by_contra hh
    exact hx (subset_tsupport f hh)
  simp [weightForm, h]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem weightForm_comm (f g : M → ℝ) (A : Form E M k) :
    weightForm f (weightForm g A) = weightForm g (weightForm f A) := by
  funext x
  simp [weightForm, smul_smul, mul_comm]

theorem weighted_fullChart_integrable (b : Basis (Fin n) ℝ E)
    (A : Form E M n) (hA : A.IsSmooth) (p : M) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hc : IsCompact (tsupport f))
    (hs : tsupport f ⊆ (chartAt E p).source) :
    IntegrableOn (topFormCoefficient b (weightForm f A) p) (chartAt E p).target μ :=
  integrable_fullChart_of_compact_vanishing μ b _ (weightForm_isSmooth f hf A hA) p hc hs
    (fun _ hx => weightForm_eq_zero_of_not_tsupport f A hx)

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem chartImage_open_region (p : M) {R : Set M} (hopen : IsOpen R)
    (hsub : R ⊆ (chartAt E p).source) : IsOpen (chartAt E p '' R) := by
  let e := chartAt E p
  exact e.isOpen_image_of_subset_source hopen hsub

omit [IsManifold 𝓘(ℝ,E) ∞ M] [Measure.IsAddHaarMeasure μ] in
private theorem fullChart_restrict_region (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (p : M) {R : Set M} (hR : IsOpen R) (hsub : R ⊆ (chartAt E p).source)
    (hz : ∀ x ∈ (chartAt E p).source, x ∉ R → A x = 0) :
    topFormChartIntegral μ b A p (chartAt E p).target =
      topFormChartIntegral μ b A p (chartAt E p '' R) := by
  let e := chartAt E p
  have hm := (chartImage_open_region p hR hsub).measurableSet
  have hr : e '' R ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hsub hx)
  unfold topFormChartIntegral
  calc
    (∫ y in e.target, topFormCoefficient b A p y ∂μ) =
        ∫ y in (e '' R) ∪ (e.target \ e '' R), topFormCoefficient b A p y ∂μ := by
      rw [union_sdiff_self, union_eq_right.mpr hr]
    _ = _ := by
      apply integral_union_eq_left_of_forall (e.open_target.measurableSet.diff hm)
      intro y hy
      unfold topFormCoefficient Form.inChart Form.pullback
      rw [hz _ (e.map_target hy.1) (fun h => hy.2 ⟨e.symm y,h,e.right_inv hy.1⟩)]
      rfl

variable [FiniteDimensional ℝ E]

/-- A product localized by two subordinate cutoffs can be integrated
in either assigned positive chart. -/
theorem weighted_fullChart_transfer (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) (f g : M → ℝ)
    (hf : tsupport f ⊆ (chartAt E p).source) (hg : tsupport g ⊆ (chartAt E q).source) :
    topFormChartIntegral μ b (weightForm f (weightForm g A)) p (chartAt E p).target =
      topFormChartIntegral μ b (weightForm g (weightForm f A)) q (chartAt E q).target := by
  let e := chartAt E p
  let e' := chartAt E q
  let R := e.source ∩ e'.source
  have hopen : IsOpen R := e.open_source.inter e'.open_source
  have hp : R ⊆ e.source := inter_subset_left
  have hq : R ⊆ e'.source := inter_subset_right
  rw [← weightForm_comm f g A]
  have hz₁ : ∀ x ∈ e.source, x ∉ R → weightForm f (weightForm g A) x = 0 := by
    intro x hx hh
    change f x • weightForm g A x = 0
    rw [weightForm_eq_zero_of_not_tsupport g A (fun h => hh ⟨hx,hg h⟩), smul_zero]
  have hz₂ : ∀ x ∈ e'.source, x ∉ R → weightForm f (weightForm g A) x = 0 := by
    intro x hx hh
    exact weightForm_eq_zero_of_not_tsupport f _ (fun h => hh ⟨hf h,hx⟩)
  rw [fullChart_restrict_region μ b _ p hopen hp hz₁, fullChart_restrict_region μ b _ q hopen hq hz₂]
  exact (topFormChartIntegral_sameRegion μ b ho _ p q R hp hq
    (chartImage_open_region p hopen hp).measurableSet).symm


variable {κ : Type*} [Fintype κ]

omit [FiniteDimensional ℝ E] in
/-- Recombine a finite partition inside a chart after multiplying by a
compactly supported smooth cutoff subordinate to that chart. -/
theorem fullChart_sum_refinement (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (hA : A.IsSmooth) (p : M) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt E p).source)
    (P : FiniteChartCutoffs κ E M) :
    topFormChartIntegral μ b (weightForm f A) p (chartAt E p).target =
      ∑ j, topFormChartIntegral μ b (weightForm f (weightForm (P.weight j) A)) p
        (chartAt E p).target := by
  unfold topFormChartIntegral
  rw [← integral_finsetSum Finset.univ (fun j _ =>
    weighted_fullChart_integrable μ b _ (weightForm_isSmooth _ (P.smooth j) A hA) p f hf hc hs)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [topFormCoefficient_weight, ← Finset.mul_sum, ← Finset.sum_mul, P.total, one_mul]

/-- The genuine finite-partition integral does not depend on the finite
subordinate smooth partition. Each summand of the product refinement
is compared using the actual chart change of variables. -/
theorem finiteTopIntegral_independent (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (hA : A.IsSmooth)
    (P : FiniteChartCutoffs ι E M) (Q : FiniteChartCutoffs κ E M) :
    finiteTopIntegral μ b A P = finiteTopIntegral μ b A Q := by
  unfold finiteTopIntegral
  calc
    _ = ∑ i, ∑ j, topFormChartIntegral μ b (weightForm (P.weight i) (weightForm (Q.weight j) A))
          (P.center i) (chartAt E (P.center i)).target :=
      Finset.sum_congr rfl (fun i _ => fullChart_sum_refinement μ b A hA (P.center i)
        (P.weight i) (P.smooth i) (P.compact i) (P.subordinate i) Q)
    _ = ∑ i, ∑ j, topFormChartIntegral μ b (weightForm (Q.weight j) (weightForm (P.weight i) A))
          (Q.center j) (chartAt E (Q.center j)).target :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        weighted_fullChart_transfer μ b ho A (P.center i) (Q.center j)
          (P.weight i) (Q.weight j) (P.subordinate i) (Q.subordinate j)))
    _ = ∑ j, ∑ i, topFormChartIntegral μ b (weightForm (Q.weight j) (weightForm (P.weight i) A))
          (Q.center j) (chartAt E (Q.center j)).target := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun j _ => (fullChart_sum_refinement μ b A hA (Q.center j)
      (Q.weight j) (Q.smooth j) (Q.compact j) (Q.subordinate j) P).symm)


/-- A compactly supported smooth form contained in one chart has
partition integral equal to its single-chart integral. -/
theorem finiteTopIntegral_singleChart (b : Basis (Fin n) ℝ E)
    (ho : PositiveAtlas b M) (A : Form E M n) (hA : A.IsSmooth)
    (P : FiniteChartCutoffs ι E M) (p : M) {K : Set M}
    (hc : IsCompact K) (hk : K ⊆ (chartAt E p).source)
    (hzero : ∀ x ∉ K, A x = 0) :
    finiteTopIntegral μ b A P = topFormChartIntegral μ b A p (chartAt E p).target := by
  unfold finiteTopIntegral
  have htransfer (i : ι) :
      topFormChartIntegral μ b (weightForm (P.weight i) A) (P.center i)
        (chartAt E (P.center i)).target =
      topFormChartIntegral μ b (weightForm (P.weight i) A) p (chartAt E p).target := by
    let e := chartAt E (P.center i)
    let e' := chartAt E p
    let R := e.source ∩ e'.source
    have hopen : IsOpen R := e.open_source.inter e'.open_source
    have hp : R ⊆ e.source := inter_subset_left
    have hq : R ⊆ e'.source := inter_subset_right
    have hz₁ : ∀ x ∈ e.source, x ∉ R → weightForm (P.weight i) A x = 0 := by
      intro x hx hh
      change P.weight i x • A x = 0
      rw [hzero x (fun h => hh ⟨hx,hk h⟩), smul_zero]
    have hz₂ : ∀ x ∈ e'.source, x ∉ R → weightForm (P.weight i) A x = 0 := by
      intro x hx hh
      exact weightForm_eq_zero_of_not_tsupport _ _ (fun h => hh ⟨P.subordinate i h,hx⟩)
    rw [fullChart_restrict_region μ b _ _ hopen hp hz₁, fullChart_restrict_region μ b _ p hopen hq hz₂]
    exact (topFormChartIntegral_sameRegion μ b ho _ _ p R hp hq
      (chartImage_open_region _ hopen hp).measurableSet).symm
  rw [Finset.sum_congr rfl (fun i _ => htransfer i)]
  unfold topFormChartIntegral
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_fullChart_of_compact_vanishing μ b _
      (weightForm_isSmooth _ (P.smooth i) A hA) p hc hk (fun x hx => by
        simp [weightForm, hzero x hx]))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [topFormCoefficient_weight, ← Finset.sum_mul, P.total, one_mul]

#print axioms weightForm_inChart
#print axioms weightForm_isSmooth
#print axioms topFormCoefficient_weight
#print axioms integrable_fullChart_of_compact_vanishing
#print axioms weighted_fullChart_integrable
#print axioms weighted_fullChart_transfer
#print axioms fullChart_sum_refinement
#print axioms finiteTopIntegral_independent
#print axioms finiteTopIntegral_singleChart

end CannasHarness.Smooth.Ch17TopFormPartition
