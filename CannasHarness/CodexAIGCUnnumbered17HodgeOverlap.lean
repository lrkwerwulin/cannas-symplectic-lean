import CannasHarness.CodexAIGCUnnumbered17VariableHodgeStar
import CannasHarness.CodexAIGCUnnumbered15ChartNaturality

/-! Cannas da Silva §17.1, PDF106:b007 (printed 98): naturality of
the genuine variable-metric Hodge star in oriented coordinates. -/

set_option autoImplicit false
noncomputable section

open Set Module
open scoped BigOperators ContDiff Manifold

namespace CannasHarness.Smooth.Ch17HodgeOverlap

open Ch17HodgeStar Ch17HodgeCovector Ch17VariableHodgeStar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n k l : ℕ}

/-- Pull back the actual positive inner product by a linear equivalence. -/
def pullMetric (e : E ≃L[ℝ] F) (g : PositiveInnerProduct F) : PositiveInnerProduct E where
  bilinear := LinearMap.BilinForm.comp g.bilinear e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
  symmetric := fun x y => g.symmetric (e x) (e y)
  positive := fun x hx => g.positive (e x) (fun he => hx (e.injective (he.trans (map_zero e).symm)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem pullMetric_apply (e : E ≃L[ℝ] F) (g : PositiveInnerProduct F) (u v : E) :
    (pullMetric e g).bilinear u v = g.bilinear (e u) (e v) := rfl

private theorem basisCovector_map_pull (b : Basis (Fin n) ℝ E) (e : E ≃L[ℝ] F)
    (I : Index n k) (v : Fin k → E) :
    basisCovector (b.map e.toLinearEquiv) I (e ∘ v) = basisCovector b I v := by
  simp only [basisCovector_apply, exteriorPower.basis_repr_apply]
  simp [exteriorPower.ιMultiDual_apply_ιMulti, Function.comp_def]

/-- Exact pullback of the signed inverse-Gram formula in a transported
coordinate frame. No smooth orthonormal frame is involved. -/
theorem coordinateHodgeStar_map_pull (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (e : E ≃L[ℝ] F) (g : PositiveInnerProduct F) (A : AlternatingFiber F k) :
    coordinateHodgeStar b h (gramOfMetric b (pullMetric e g))
        (A.compContinuousLinearMap e.toContinuousLinearMap) =
      (coordinateHodgeStar (b.map e.toLinearEquiv) h (gramOfMetric (b.map e.toLinearEquiv) g) A).compContinuousLinearMap e.toContinuousLinearMap := by
  have hg : gramOfMetric b (pullMetric e g) = gramOfMetric (b.map e.toLinearEquiv) g := by
    ext i j
    simp [gramOfMetric]
  rw [hg]
  ext v
  simp only [coordinateHodgeStar, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  change _ = gramDensity _ • ∑ I : Index n k, _ • (shuffleSign h I •
    basisCovector (b.map e.toLinearEquiv) (complement h I) (e ∘ v))
  have hb (J : Index n k) : (↑e.toContinuousLinearMap : E → F) ∘ basisTuple b J =
      basisTuple (b.map e.toLinearEquiv) J := by
    funext j
    simp [basisTuple]
  simp only [basisCovector_map_pull, hb]

section Orthonormal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pointwise orthonormalization of an actual positive bilinear form,
using the auxiliary norm defined by that metric only within the proof. -/
theorem metric_exists_oriented_orthonormal_basis (b : Basis (Fin n) ℝ V) (g : PositiveInnerProduct V) :
    ∃ c : Basis (Fin n) ℝ V, g.bilinear = c.toDual ∧ c.orientation = b.orientation := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => g.bilinear x y
      conj_inner_symm := by intro x y; simpa using g.symmetric y x
      re_inner_nonneg := by
        intro x
        change 0 ≤ g.bilinear x x
        rcases eq_or_ne x 0 with rfl | h
        · simp
        · exact (g.positive x h).le
      add_left := by intro x y z; exact LinearMap.congr_fun (map_add g.bilinear x y) z
      smul_left := by intro x y a; simp
      definite := by
        intro x h
        by_contra hn
        exact (g.positive x hn).ne' h }
  letI : InnerProductSpace.Core ℝ V := core
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : PreInnerProductSpace.Core ℝ V := core.toCore
  letI : NormedSpace ℝ V := InnerProductSpace.Core.toNormedSpace
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  cases n with
  | zero =>
      exact ⟨b, (metric_eq_toDual_iff_orthonormal b g).2 (fun i => Fin.elim0 i), rfl⟩
  | succ n =>
      let c := b.orientation.finOrthonormalBasis (Nat.succ_pos n) ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin _))
      refine ⟨c.toBasis, (metric_eq_toDual_iff_orthonormal c.toBasis g).2 ?_, ?_⟩
      · intro i j
        exact (orthonormal_iff_ite.mp c.orthonormal) i j
      · exact b.orientation.finOrthonormalBasis_orientation _ _

end Orthonormal

/-- Naturality under an oriented tangent-space isometry, with arbitrary
fixed positive reference frames on the source and target. -/
theorem coordinateHodgeStar_pull (b : Basis (Fin n) ℝ E) (c : Basis (Fin n) ℝ F)
    (h : k+l=n) (e : E ≃L[ℝ] F) (g : PositiveInnerProduct F)
    (he : (b.map e.toLinearEquiv).orientation = c.orientation) (A : AlternatingFiber F k) :
    coordinateHodgeStar b h (gramOfMetric b (pullMetric e g))
        (A.compContinuousLinearMap e.toContinuousLinearMap) =
      (coordinateHodgeStar c h (gramOfMetric c g) A).compContinuousLinearMap e.toContinuousLinearMap := by
  rw [coordinateHodgeStar_map_pull]
  obtain ⟨d, hd, hc⟩ := metric_exists_oriented_orthonormal_basis c g
  rw [coordinateHodgeStar_eq_of_oriented_frames _ c d h g hd (hc.trans he.symm) hc A]


section ActualAtlas

open Ch15ChartNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem chartMDiff (p : M) :
    (chartAt E p).MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := by
  constructor
  · intro x hx
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro y hy
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- The derivative of the actual chart change, bundled as a continuous
linear equivalence by differentiating the forward and inverse charts. -/
def chartOverlapEquiv (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) : E ≃L[ℝ] E :=
  let h := (chartTransition_source (E := E) p q) ▸ hy
  ((chartMDiff p).symm.mfderiv h.1).trans ((chartMDiff q).mfderiv h.2)

omit [FiniteDimensional ℝ E] in
theorem chartOverlapEquiv_deriv (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    (chartOverlapEquiv p q y hy).toContinuousLinearMap =
      fderiv ℝ (chartTransition (E := E) p q) y :=
  (chartTransition_fderiv p q y hy).symm

/-- Positivity of the literal Jacobians of the chosen real atlas, the
ordinary orientation condition in the fixed model frame. -/
def PositiveAtlas (_b : Basis (Fin n) ℝ E) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ (p q : M) (y : E), y ∈ (chartTransition (E := E) p q).source →
    0 < LinearMap.det (fderiv ℝ (chartTransition (E := E) p q) y).toLinearMap

omit [FiniteDimensional ℝ E] in
theorem chartOverlapEquiv_oriented (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    (b.map (chartOverlapEquiv p q y hy).toLinearEquiv).orientation = b.orientation := by
  rw [Basis.orientation_comp_linearEquiv_eq_iff_det_pos]
  change 0 < LinearMap.det (chartOverlapEquiv p q y hy).toContinuousLinearMap.toLinearMap
  rw [chartOverlapEquiv_deriv]
  exact ho p q y hy

/-- The literal pullback of the metric by the inverse chart. The values
outside its open target will never enter a coordinate theorem. -/
def metricInChart (g : RiemannianMetric E M) (p : M) (y : E) : PositiveInnerProduct E :=
  by
    classical
    exact if hy : y ∈ (chartAt E p).target then
      pullMetric (show E ≃L[ℝ] E from (chartMDiff p).symm.mfderiv hy) (g ((chartAt E p).symm y))
    else g ((chartAt E p).symm y)

omit [FiniteDimensional ℝ E] in
private theorem metric_eq_of_bilinear_eq (g h : PositiveInnerProduct E)
    (hh : ∀ u v, g.bilinear u v = h.bilinear u v) : g = h := by
  have he : g.bilinear = h.bilinear := by ext u v; exact hh u v
  cases g
  cases h
  cases he
  rfl

omit [FiniteDimensional ℝ E] in
private theorem inverseChartOverlap_vector (p q : M) (y w : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q).symm (chartTransition (E := E) p q y)
      (chartOverlapEquiv p q y hy w) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y w := by
  have hys : (chartAt E p).symm y ∈ (chartAt E q).source :=
    ((chartTransition_source (E := E) p q) ▸ hy).2
  have hh := DFunLike.congr_fun (chartInverse_forwardDeriv q _ hys)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y w)
  exact hh

omit [FiniteDimensional ℝ E] in
theorem metricInChart_overlap (g : RiemannianMetric E M) (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    metricInChart g p y =
      pullMetric (chartOverlapEquiv p q y hy) (metricInChart g q (chartTransition (E := E) p q y)) := by
  have hs := (chartTransition_source (E := E) p q) ▸ hy
  have ht := chartTransition_mapsTo p q hy
  have hpoint : (chartAt E q).symm (chartTransition (E := E) p q y) = (chartAt E p).symm y :=
    (chartAt E q).left_inv hs.2
  apply metric_eq_of_bilinear_eq
  intro u v
  unfold metricInChart
  rw [dif_pos hs.1, dif_pos ht]
  simp only [pullMetric_apply]
  change (g ((chartAt E p).symm y)).bilinear _ _ =
    (g ((chartAt E q).symm (chartTransition (E := E) p q y))).bilinear
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q).symm (chartTransition (E := E) p q y)
        (chartOverlapEquiv p q y hy u))
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q).symm (chartTransition (E := E) p q y)
        (chartOverlapEquiv p q y hy v))
  rw [inverseChartOverlap_vector p q y u hy, inverseChartOverlap_vector p q y v hy]
  exact congrArg (fun x : M => (g x).bilinear _ _) hpoint.symm

omit [FiniteDimensional ℝ E] in
theorem realForm_inChart_overlap (A : Form E M k) (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    Form.inChart A p y =
      (Form.inChart A q (chartTransition (E := E) p q y)).compContinuousLinearMap
        (chartOverlapEquiv p q y hy).toContinuousLinearMap := by
  have hs := (chartTransition_source (E := E) p q) ▸ hy
  have hpoint : (chartAt E q).symm (chartTransition (E := E) p q y) = (chartAt E p).symm y :=
    (chartAt E q).left_inv hs.2
  ext v
  change A ((chartAt E p).symm y) _ = A ((chartAt E q).symm (chartTransition (E := E) p q y)) _
  let W (x : M) : AlternatingFiber E k := A x
  change W _ _ = W _ _
  rw [congrArg W hpoint]
  congr 1
  funext i
  exact (inverseChartOverlap_vector p q y (v i) hy).symm

/-- The variable-metric star in a specified chart, on the actual
continuous alternating forms obtained by inverse-chart pullback. -/
def starInChart (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (A : Form E M k) (p : M) (y : E) : AlternatingFiber E l :=
  coordinateHodgeStar b h (gramOfMetric b (metricInChart g p y)) (Form.inChart A p y)

theorem starInChart_overlap (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A : Form E M k) (p q : M)
    (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    starInChart b h g A p y =
      (starInChart b h g A q (chartTransition (E := E) p q y)).compContinuousLinearMap
        (fderiv ℝ (chartTransition (E := E) p q) y) := by
  unfold starInChart
  rw [metricInChart_overlap g p q y hy, realForm_inChart_overlap A p q y hy,
    ← chartOverlapEquiv_deriv p q y hy]
  exact coordinateHodgeStar_pull b b h _ _ (chartOverlapEquiv_oriented b ho p q y hy) _


/-- Chartwise smoothness of the actual coordinate coefficients of a
positive metric. Chart independence of the star uses only orientation,
not this regularity condition. -/
def MetricCoefficientsSmooth (b : Basis (Fin n) ℝ E) (g : RiemannianMetric E M) : Prop :=
  ∀ (p : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun y => (metricInChart g p y).bilinear (b i) (b j))
      (chartAt E p).target

theorem starInChart_isSmooth (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M k) (hA : A.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (starInChart b h g A p) (chartAt E p).target :=
  coordinateHodgeStar_smooth_of_metric b h (metricInChart g p) (Form.inChart A p)
    _ (hg p) (hA p)

/-- The normalized stars in the real model charts define an actual real
differential form, using the chart centered at each evaluation point. -/
def manifoldHodgeStar (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (A : Form E M k) : Form E M l :=
  fun q => (starInChart b h g A q (chartAt E q q)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q) q)

theorem manifoldHodgeStar_inChart (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A : Form E M k) (p : M) :
    EqOn (Form.inChart (manifoldHodgeStar b h g A) p) (starInChart b h g A p) (chartAt E p).target := by
  intro y hy
  let q := (chartAt E p).symm y
  have hyt : y ∈ (chartTransition (E := E) p q).source := by
    rw [chartTransition_source]
    exact ⟨hy, mem_chart_source E q⟩
  rw [starInChart_overlap b ho h g A p q y hyt, chartTransition_fderiv p q y hyt]
  rfl

theorem manifoldHodgeStar_isSmooth (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M k) (hA : A.IsSmooth) :
    (manifoldHodgeStar b h g A).IsSmooth := by
  intro p
  exact (starInChart_isSmooth b h g hg A hA p).congr (manifoldHodgeStar_inChart b ho h g A p)

omit [FiniteDimensional ℝ E] in
/-- Actual exterior differentiation of a smooth chart presentation
respects the chart changes whenever the family obeys the real covariant
overlap equation. -/
theorem realChartExteriorDerivative_overlap
    (B : M → E → AlternatingFiber E k)
    (hB : ∀ p, ContDiffOn ℝ ∞ (B p) (chartAt E p).target)
    (hBo : ∀ (p q : M) (y : E), y ∈ (chartTransition (E := E) p q).source →
      B p y = (B q (chartTransition (E := E) p q y)).compContinuousLinearMap
        (fderiv ℝ (chartTransition (E := E) p q) y))
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    let t := chartTransition (E := E) p q
    extDerivWithin (B p) (chartAt E p).target y =
      (extDerivWithin (B q) (chartAt E q).target (t y)).compContinuousLinearMap (fderiv ℝ t y) := by
  dsimp only
  let t := chartTransition (E := E) p q
  have hyp : y ∈ (chartAt E p).target :=
    ((chartTransition_source (E := E) p q) ▸ hy).1
  have hp : extDerivWithin (B p) (chartAt E p).target y = extDerivWithin (B p) t.source y := by
    simp only [extDerivWithin, fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hyp),
      fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]
  have hv : MapsTo t t.source (chartAt E q).target := chartTransition_mapsTo p q
  have heq : EqOn (B p)
      (fun z => (B q (t z)).compContinuousLinearMap (fderivWithin ℝ t t.source z)) t.source := by
    intro z hz
    dsimp only
    rw [fderivWithin_of_mem_nhds (t.open_source.mem_nhds hz)]
    exact hBo p q z hz
  rw [hp, extDerivWithin_congr' heq hy]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  rw [extDerivWithin_pullback ((hB q).differentiableOn (by simp) _ (hv hy))
    (chartTransition_contDiffAt p q y hy).contDiffWithinAt h2
    t.open_source.uniqueDiffOn (subset_closure (t.open_source.interior_eq.symm ▸ hy)) hy hv,
    fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]

theorem metricCodifferentialInChart_overlap (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (hk : k+1≤n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    let t := chartTransition (E := E) p q
    metricCodifferentialWithin b hk (metricInChart g p) (chartAt E p).target (Form.inChart A p) y =
      (metricCodifferentialWithin b hk (metricInChart g q) (chartAt E q).target (Form.inChart A q) (t y)).compContinuousLinearMap (fderiv ℝ t y) := by
  dsimp only
  let hs : (k+1)+(n-(k+1))=n := by omega
  have hd := realChartExteriorDerivative_overlap (fun p => starInChart b hs g A p)
    (starInChart_isSmooth b hs g hg A hA) (starInChart_overlap b ho hs g A) p q y hy
  dsimp only at hd
  unfold metricCodifferentialWithin
  change ((-1 : ℝ)^(n*(k+2)+1)) •
    coordinateHodgeStar b _ _ (extDerivWithin (starInChart b hs g A p) (chartAt E p).target y) = _
  rw [hd, metricInChart_overlap g p q y hy, ← chartOverlapEquiv_deriv p q y hy,
    coordinateHodgeStar_pull b b _ _ _ (chartOverlapEquiv_oriented b ho p q y hy)]
  rfl


omit [FiniteDimensional ℝ E] in
/-- Fixed-chart normalization of the harness's actual real exterior
derivative. This is the real-valued form of chart naturality. -/
theorem realExteriorDerivative_inChart (A : Form E M k) (hA : A.IsSmooth) (p : M) :
    EqOn (Form.inChart A.exteriorDerivative p)
      (extDerivWithin (Form.inChart A p) (chartAt E p).target) (chartAt E p).target := by
  intro y hy
  let q := (chartAt E p).symm y
  have hyt : y ∈ (chartTransition (E := E) p q).source := by
    rw [chartTransition_source]
    exact ⟨hy, mem_chart_source E q⟩
  have hh := realChartExteriorDerivative_overlap (Form.inChart A) hA
    (fun p q z hz => by
      rw [← chartOverlapEquiv_deriv p q z hz]
      exact realForm_inChart_overlap A p q z hz) p q y hyt
  dsimp only at hh
  rw [hh, chartTransition_fderiv p q y hyt]
  rfl

omit [FiniteDimensional ℝ E] in
theorem realExteriorDerivative_isSmooth (A : Form E M k) (hA : A.IsSmooth) :
    A.exteriorDerivative.IsSmooth := by
  intro p
  let s := (chartAt E p).target
  let L : (E →L[ℝ] AlternatingFiber E k) →L[ℝ] AlternatingFiber E (k+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  have hD : ContDiffOn ℝ ∞ (extDerivWithin (Form.inChart A p) s) s :=
    L.contDiff.comp_contDiffOn
      ((hA p).fderivWithin (chartAt E p).open_target.uniqueDiffOn (by rw [ENat.coe_top_add_one]))
  exact hD.congr (realExteriorDerivative_inChart A hA p)

/-- The genuine manifold operator is the signed composition of the
actual glued Hodge stars with the actual real exterior derivative. -/
def manifoldMetricCodifferential (b : Basis (Fin n) ℝ E) (hk : k+1≤n)
    (g : RiemannianMetric E M) (A : Form E M (k+1)) : Form E M k :=
  fun x => ((-1 : ℝ)^(n*(k+2)+1)) •
    manifoldHodgeStar b (show ((n-(k+1))+1)+k=n by omega) g
      (manifoldHodgeStar b (show (k+1)+(n-(k+1))=n by omega) g A).exteriorDerivative x

theorem manifoldMetricCodifferential_inChart (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (hk : k+1≤n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (p : M) :
    EqOn (Form.inChart (manifoldMetricCodifferential b hk g A) p)
      (metricCodifferentialWithin b hk (metricInChart g p) (chartAt E p).target (Form.inChart A p))
      (chartAt E p).target := by
  intro y hy
  let h₁ : (k+1)+(n-(k+1))=n := by omega
  let h₂ : ((n-(k+1))+1)+k=n := by omega
  let B := manifoldHodgeStar b h₁ g A
  have hB : B.IsSmooth := manifoldHodgeStar_isSmooth b ho h₁ g hg A hA
  change ((-1 : ℝ)^(n*(k+2)+1)) • Form.inChart (manifoldHodgeStar b h₂ g B.exteriorDerivative) p y = _
  rw [manifoldHodgeStar_inChart b ho h₂ g B.exteriorDerivative p hy]
  unfold starInChart
  rw [realExteriorDerivative_inChart B hB p hy,
    extDerivWithin_congr' (manifoldHodgeStar_inChart b ho h₁ g A p) hy]
  rfl

theorem manifoldMetricCodifferential_isSmooth (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (hk : k+1≤n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M (k+1)) (hA : A.IsSmooth) :
    (manifoldMetricCodifferential b hk g A).IsSmooth := by
  intro p
  exact (metricCodifferentialWithin_smooth b hk (metricInChart g p) (chartAt E p).target
    (chartAt E p).open_target (Form.inChart A p) (hg p) (hA p)).congr
      (manifoldMetricCodifferential_inChart b ho hk g hg A hA p)

#print axioms realExteriorDerivative_inChart
#print axioms realExteriorDerivative_isSmooth
#print axioms manifoldMetricCodifferential
#print axioms manifoldMetricCodifferential_inChart
#print axioms manifoldMetricCodifferential_isSmooth

#print axioms manifoldHodgeStar
#print axioms manifoldHodgeStar_inChart
#print axioms manifoldHodgeStar_isSmooth
#print axioms realChartExteriorDerivative_overlap
#print axioms metricCodifferentialInChart_overlap

end ActualAtlas

#print axioms metricInChart_overlap
#print axioms realForm_inChart_overlap
#print axioms starInChart_overlap

#print axioms coordinateHodgeStar_map_pull
#print axioms metric_exists_oriented_orthonormal_basis
#print axioms coordinateHodgeStar_pull

end CannasHarness.Smooth.Ch17HodgeOverlap
