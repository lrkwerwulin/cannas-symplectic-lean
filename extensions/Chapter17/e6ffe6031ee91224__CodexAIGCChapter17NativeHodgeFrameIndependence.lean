import CannasHarness.CodexAIGCChapter17NativeHistoricalScalarOperatorBridge

/-! The genuine metric codifferential does not depend on the reference
basis of an already positively transitioning atlas. The pointwise star
keeps its sign for a similarly oriented basis and reverses its sign for
an oppositely oriented one. Both signs cancel in the two-star operator. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Module
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch17NativeHodgeFrameIndependence
open Ch17HodgeStar Ch17HodgeCovector Ch17VariableHodgeStar Ch17HodgeOverlap
  Ch17ManifoldHodgeLaplacian Ch30CartanPrincipal

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n k l : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Changing the orientation of one orthonormal frame by a single
reflection leaves the actual underlying positive inner product unchanged. -/
theorem adjustedBasis_metric_eq [Nonempty (Fin n)] (b : Basis (Fin n) ℝ E)
    (o : Orientation ℝ E (Fin n)) (g : PositiveInnerProduct E) (hg : g.bilinear = b.toDual) :
    g.bilinear = (b.adjustToOrientation o).toDual := by
  apply (metric_eq_toDual_iff_orthonormal _ g).mpr
  have hb := (metric_eq_toDual_iff_orthonormal _ g).mp hg
  intro i j
  by_cases hij : i = j
  · subst j
    rcases b.adjustToOrientation_apply_eq_or_eq_neg o i with hi | hi
    · rw [hi,hb]
    · simp only [hi,map_neg,LinearMap.neg_apply,neg_neg,hb]
  · rcases b.adjustToOrientation_apply_eq_or_eq_neg o i with hi | hi <;>
      rcases b.adjustToOrientation_apply_eq_or_eq_neg o j with hj | hj <;>
      simp only [hi,hj,map_neg,LinearMap.neg_apply,hb,if_neg hij,neg_zero]

omit [FiniteDimensional ℝ E] in
/-- Opposite orientations of a reflected orthonormal frame give the
negative top exterior volume, with no equality of magnitudes assumed. -/
theorem adjustedBasis_volume_eq_neg [Nonempty (Fin n)] (b : Basis (Fin n) ℝ E)
    (o : Orientation ℝ E (Fin n)) (ho : o ≠ b.orientation) :
    volumeWedge (b.adjustToOrientation o) = -volumeWedge b := by
  let d := b.adjustToOrientation o
  have hne : d.orientation ≠ b.orientation := by simpa [d] using ho
  have hd : d.det b = -1 := by
    rcases b.det_adjustToOrientation o with h | h
    · have hpos : 0 < d.det b := by
        have hx := DFunLike.congr_fun h (b : Fin n → E)
        change d.det b = b.det b at hx
        rw [hx, Basis.det_self]
        norm_num
      exact (hne ((d.orientation_eq_iff_det_pos b).mpr hpos)).elim
    · have hx := DFunLike.congr_fun h (b : Fin n → E)
      change d.det b = -(b.det b) at hx
      rw [Basis.det_self] at hx
      exact hx
  have hv := volumeWedge_changeBasis d b
  rw [hd] at hv
  have hneg : volumeWedge b = -volumeWedge d := by
    exact hv.trans (neg_one_smul ℝ (volumeWedge d))
  change volumeWedge d = -volumeWedge b
  rw [hneg,neg_neg]

private theorem exteriorEquivCAM_eq_of_same_metric (b c : Basis (Fin n) ℝ E)
    (h : b.toDual = c.toDual) :
    exteriorEquivCAM b k = exteriorEquivCAM c k := by
  apply LinearEquiv.ext
  intro u
  ext v
  rw [exteriorEquivCAM_apply_pairing b b.toDual b.coe_toDual_self,
    exteriorEquivCAM_apply_pairing c c.toDual c.coe_toDual_self, h]

private theorem starCAM_eq_neg_of_metric_volume (b c : Basis (Fin n) ℝ E)
    (h : k+l=n) (hg : b.toDual = c.toDual) (hv : volumeWedge c = -volumeWedge b)
    (A : AlternatingFiber E k) :
    starCAM c h A = -starCAM b h A := by
  have heK : exteriorEquivCAM c k = exteriorEquivCAM b k :=
    exteriorEquivCAM_eq_of_same_metric c b hg.symm
  have heL : exteriorEquivCAM c l = exteriorEquivCAM b l :=
    exteriorEquivCAM_eq_of_same_metric c b hg.symm
  let x := (exteriorEquivCAM b k).symm A
  have hs : hodgeStarBetween c h x = -hodgeStarBetween b h x := by
    apply wedge_right_separates b h
    intro y
    have hcx (i : Fin n) : b.toDual (c i) = c.coord i := hg ▸ c.coe_toDual_self i
    rw [wedge_hodgeStar_eq_pairing_volume c h b.toDual hcx, hv]
    change exteriorPairing b.toDual k y x • (-(volumeWedge b : ExteriorAlgebra ℝ E)) =
      (y : ExteriorAlgebra ℝ E) * (-(hodgeStarBetween b h x : ExteriorAlgebra ℝ E))
    rw [smul_neg,mul_neg,wedge_hodgeStar_eq_pairing_volume b h b.toDual b.coe_toDual_self]
  show (exteriorEquivCAM c l) (hodgeStarBetween c h ((exteriorEquivCAM c k).symm A)) =
    - (exteriorEquivCAM b l) (hodgeStarBetween b h x)
  rw [heK,heL]
  change (exteriorEquivCAM b l) (hodgeStarBetween c h x) = _
  rw [hs,map_neg]

/-- The constant ±1 orientation character of two reference bases. -/
def frameOrientationSign (b c : Basis (Fin n) ℝ E) : ℝ := by
  classical
  exact if c.orientation = b.orientation then 1 else -1

omit [FiniteDimensional ℝ E] in
theorem frameOrientationSign_square (b c : Basis (Fin n) ℝ E) :
    frameOrientationSign b c * frameOrientationSign b c = 1 := by
  unfold frameOrientationSign
  split <;> norm_num

/-- Actual inverse-Gram coordinate Hodge stars have the same orientation
character as their real model bases, for every positive metric. -/
theorem coordinateHodgeStar_change_frame (b c : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : PositiveInnerProduct E) (A : AlternatingFiber E k) :
    coordinateHodgeStar c h (gramOfMetric c g) A =
      frameOrientationSign b c • coordinateHodgeStar b h (gramOfMetric b g) A := by
  classical
  obtain ⟨e, he, heo⟩ := metric_exists_oriented_orthonormal_basis b g
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b e h g he heo]
  by_cases hbc : c.orientation = b.orientation
  · rw [frameOrientationSign, if_pos hbc, one_smul]
    exact coordinateHodgeStar_eq_of_orthonormal_reference c e h g he (heo.trans hbc.symm) A
  · have hN : Nonempty (Fin n) := by
      by_contra hn
      letI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      exact hbc ((Basis.orientation_isEmpty c).trans (Basis.orientation_isEmpty b).symm)
    letI : Nonempty (Fin n) := hN
    let d := e.adjustToOrientation c.orientation
    have hd : g.bilinear = d.toDual := adjustedBasis_metric_eq e c.orientation g he
    have hdo : d.orientation = c.orientation := e.orientation_adjustToOrientation _
    have hv : volumeWedge d = -volumeWedge e :=
      adjustedBasis_volume_eq_neg e c.orientation (fun h => hbc (h.trans heo))
    rw [frameOrientationSign, if_neg hbc,
      coordinateHodgeStar_eq_of_orthonormal_reference c d h g hd hdo]
    exact (starCAM_eq_neg_of_metric_volume e d h (he.symm.trans hd) hv A).trans
      (neg_one_smul ℝ (starCAM e h A)).symm

end Pointwise

section Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {n k l : ℕ}

/-- This fixed atlas's Jacobian condition is unchanged by the name of
the model basis. The condition is still required; this does not turn an
arbitrary atlas into a positively transitioning one. -/
theorem positiveAtlas_change_frame (b c : Basis (Fin n) ℝ E) :
    PositiveAtlas b M ↔ PositiveAtlas c M := Iff.rfl

/-- The same smooth metric coefficients, written in a different fixed
basis, are finite sums of constant multiples of the original ones. -/
theorem metricCoefficientsSmooth_change_frame (b c : Basis (Fin n) ℝ E)
    (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g) :
    MetricCoefficientsSmooth c g := by
  intro p i j
  let a : Fin n → ℝ := b.repr (c i)
  let d : Fin n → ℝ := b.repr (c j)
  have hxy (y : E) :
      (metricInChart g p y).bilinear (c i) (c j) =
        ∑ u, ∑ v, (a u * d v) * (metricInChart g p y).bilinear (b u) (b v) := by
    let Q := (metricInChart g p y).bilinear
    change Q (c i) (c j) = ∑ u, ∑ v, (a u * d v) * Q (b u) (b v)
    have ha : (∑ u : Fin n, a u • b u) = c i := b.sum_repr _
    have hd : (∑ v : Fin n, d v • b v) = c j := b.sum_repr _
    rw [← ha, ← hd]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    ring
  have hs : ContDiffOn ℝ ∞
      (fun y : E => ∑ u, ∑ v, (a u * d v) * (metricInChart g p y).bilinear (b u) (b v))
      (chartAt E p).target := by
    apply ContDiffOn.sum
    intro u _
    apply ContDiffOn.sum
    intro v _
    exact contDiffOn_const.mul (hg p u v)
  exact hs.congr (fun y _ => hxy y)

/-- The literal glued Hodge star changes by the single constant
orientation character, not a chart-dependent sign or metric rescaling. -/
theorem manifoldHodgeStar_change_frame (b c : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (A : Form E M k) :
    manifoldHodgeStar c h g A =
      frameOrientationSign b c • manifoldHodgeStar b h g A := by
  funext p
  unfold manifoldHodgeStar starInChart
  rw [coordinateHodgeStar_change_frame b c h]
  rfl

/-- The actual star is homogeneous on real manifold forms, without
assuming smoothness for its pointwise argument. -/
theorem manifoldHodgeStar_smul (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (a : ℝ) (A : Form E M k) :
    manifoldHodgeStar b h g (a • A) = a • manifoldHodgeStar b h g A := by
  funext p
  let y := chartAt E p p
  let Q := metricInChart g p y
  let L := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p
  obtain ⟨e,he,heo⟩ := metric_exists_oriented_orthonormal_basis b Q
  change (coordinateHodgeStar b h (gramOfMetric b Q) (a • Form.inChart A p y)).compContinuousLinearMap L =
    a • (coordinateHodgeStar b h (gramOfMetric b Q) (Form.inChart A p y)).compContinuousLinearMap L
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b e h Q he heo,
    coordinateHodgeStar_eq_of_orthonormal_reference b e h Q he heo,map_smul]
  rfl

/-- The signs of the two true Hodge stars cancel in the native
codifferential for any fixed change of frame, including orientation
reversal. This is equality of the actual differential operators. -/
theorem manifoldMetricCodifferential_change_frame (b c : Basis (Fin n) ℝ E) (hk : k+1≤n)
    (g : RiemannianMetric E M) (A : Form E M (k+1)) :
    manifoldMetricCodifferential c hk g A = manifoldMetricCodifferential b hk g A := by
  let h₁ : (k+1)+(n-(k+1))=n := by omega
  let h₂ : ((n-(k+1))+1)+k=n := by omega
  let s : ℝ := (-1)^(n*(k+2)+1)
  change s • manifoldHodgeStar c h₂ g (manifoldHodgeStar c h₁ g A).exteriorDerivative =
    s • manifoldHodgeStar b h₂ g (manifoldHodgeStar b h₁ g A).exteriorDerivative
  rw [manifoldHodgeStar_change_frame b c h₁, nativeExteriorDerivative_smul,
    manifoldHodgeStar_change_frame b c h₂, manifoldHodgeStar_smul b h₂]
  simp only [smul_smul,frameOrientationSign_square,mul_one]

/-- The full literal variable-metric Hodge Laplacian is independent of
the reference frame in every degree, including zero and top degree. -/
theorem manifoldHodgeLaplacian_change_frame (b c : Basis (Fin n) ℝ E)
    (g : RiemannianMetric E M) (q : ℕ) (hq : q≤n) (A : Form E M q) :
    manifoldHodgeLaplacian c g q hq A = manifoldHodgeLaplacian b g q hq A := by
  cases q <;> simp only [manifoldHodgeLaplacian]
  · split <;> simp only [manifoldMetricCodifferential_change_frame b c]
  · rw [manifoldMetricCodifferential_change_frame b c]
    split <;> simp only [manifoldMetricCodifferential_change_frame b c]

end Manifold

section ActiveOne

open Ch17FlatTwoGaffney Ch17EuclideanStokes Ch17TopFormLinearity
  Ch17NativeHarmonicOneFinite Ch17NativeDeRhamOneFinite Ch17NativeScalarPoissonEnergy
  Ch17NativeHistoricalScalarOperatorBridge Ch17KahlerSurfaceAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]

/-- Equality of actual subspaces of smooth harmonic one-forms, not just
an unknown-dimensional comparison, for every two reference bases. -/
theorem nativeHarmonicOneSubmodule_change_frame (b c : Basis (Fin 4) ℝ K)
    (g : RiemannianMetric K M) (hb : PositiveAtlas b M) (hc : PositiveAtlas c M)
    (gb : MetricCoefficientsSmooth b g) (gc : MetricCoefficientsSmooth c g) :
    nativeHarmonicOneSubmodule c g hc gc = nativeHarmonicOneSubmodule b g hb gb := by
  ext A
  rw [mem_nativeHarmonicOneSubmodule,mem_nativeHarmonicOneSubmodule,
    manifoldMetricCodifferential_change_frame b c]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- The actual smooth scalar correction exists for the literal operator
of *any* reference basis of this atlas, not only its canonical L² frame. -/
theorem nativeArbitraryFrameScalarPoisson_hasSmoothSolution
    (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A : SmoothForms (E := K) (M := M) 1) :
    ∃ f : SmoothForms (E := K) (M := M) 0,
      manifoldHodgeLaplacian b g 0 (Nat.zero_le 4) f.val =
        manifoldMetricCodifferential b (by decide : 1≤4) g A.val := by
  let G : NativeScalarEnergyData M :=
    ⟨g,(positiveAtlas_change_frame b (l2Frame 3)).mp ho,
      metricCoefficientsSmooth_change_frame b (l2Frame 3) g hg⟩
  obtain ⟨f,hf⟩ := nativeHistoricalScalarPoisson_hasSmoothSolution G A
  refine ⟨f,?_⟩
  rw [manifoldHodgeLaplacian_change_frame (l2Frame 3) b,
    manifoldMetricCodifferential_change_frame (l2Frame 3) b]
  exact hf

/-- The actual harmonic class map on the arbitrary reference frame is
surjective on the actual smooth degree-one de Rham quotient. -/
theorem nativeArbitraryFrameHarmonicOneClass_surjective
    (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    Function.Surjective (nativeHarmonicOneClass b g ho hg) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  change nativeDeRhamOneClass a ∈ LinearMap.range (nativeHarmonicOneClass b g ho hg)
  exact (nativeOneClass_in_harmonic_range_iff_poisson b g ho hg a).mpr
    (nativeArbitraryFrameScalarPoisson_hasSmoothSolution b g ho hg ⟨a.val,a.property.1⟩)

/-- The existing actual harmonic class map itself is a linear
equivalence for any positively transitioning fixed atlas basis. -/
def nativeArbitraryFrameHarmonicOneDeRhamEquiv
    (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    nativeHarmonicOneSubmodule b g ho hg ≃ₗ[ℝ] NativeSmoothDeRhamOne M :=
  LinearEquiv.ofBijective (nativeHarmonicOneClass b g ho hg)
    ⟨nativeHarmonicOneClass_injective b g ho hg,
      nativeArbitraryFrameHarmonicOneClass_surjective b g ho hg⟩

/-- The standard-basis restriction on Kähler first real de Rham parity
is removed: the chosen fixed reference basis is arbitrary and required
to realize the supplied symplectic tangent orientation. -/
theorem nativeArbitraryFrameKahler_projectDeRhamOne_even_finrank
    (b : Basis (Fin 4) ℝ K) (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M) :
    Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1)) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
  let e := (nativeArbitraryFrameHarmonicOneDeRhamEquiv b g.metric ha hm).trans
    (nativeSmoothDeRhamOne_equiv_project (M := M))
  exact e.finrank_eq ▸ nativeKahler_harmonicOne_even_finrank b w g J hJ hg ho ha

end ActiveOne

set_option maxHeartbeats 360000

section GlobalOrientation

open Filter Ch15ChartNaturality Ch17TopFormChartIntegral Ch17IntegratedAdjoint
  Ch17FlatTwoGaffney Ch17EuclideanStokes Ch17TopFormLinearity Ch17KahlerSurfaceAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]

/-- The centered chart's top coefficient is the evaluation on the
literal reference tangent basis obtained via inverse differentiation. -/
theorem topFormCoefficient_center_eq_actualTangentFrameFour (b : Basis (Fin 4) ℝ K)
    (A : Form K M 4) (p : M) :
    topFormCoefficient b A p (chartAt K p p) = A p (actualTangentFrameFour b p) := by
  let e := chartAt K p
  have hp : e.symm (e p) = p := e.left_inv (mem_chart_source K p)
  change A (e.symm (e p)) (fun i => mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e.symm (e p) (b i)) = _
  rw [hp]
  rfl

/-- Within the same chart a new fixed basis multiplies each signed top
coefficient by the actual change-of-basis determinant. -/
theorem topFormCoefficient_change_frame (b c : Basis (Fin 4) ℝ K)
    (A : Form K M 4) (p : M) (y : K) :
    topFormCoefficient c A p y = topFormCoefficient b A p y * b.det c := by
  unfold topFormCoefficient
  exact DFunLike.congr_fun ((Form.inChart A p y).toAlternatingMap.eq_smul_basis_det b)
    (c : Fin 4 → K)

private theorem centeredTopCoefficient_overlap (b : Basis (Fin 4) ℝ K)
    (A : Form K M 4) (p q : M) (hq : q ∈ (chartAt K p).source) :
    ∃ d : ℝ, d = (fderiv ℝ (chartTransition (E := K) p q) (chartAt K p q)).det ∧
      topFormCoefficient b A p (chartAt K p q) =
        d * topFormCoefficient b A q (chartAt K q q) := by
  let e := chartAt K p
  have hl : e.symm (e q) = q := e.left_inv hq
  have hy : e q ∈ (chartTransition (E := K) p q).source := by
    rw [chartTransition_source]
    exact ⟨e.map_source hq,by rw [mem_preimage,hl]; exact mem_chart_source K q⟩
  refine ⟨_,rfl,?_⟩
  have hz : chartTransition (E := K) p q (e q) = chartAt K q q := by
    change chartAt K q (e.symm (e q)) = _
    rw [hl]
  rw [topFormCoefficient_overlap b A p q (e q) hy,hz]

private theorem centeredTopCoefficient_pos_multiplier (b : Basis (Fin 4) ℝ K)
    (ho : PositiveAtlas b M) (A : Form K M 4) (p q : M) (hq : q ∈ (chartAt K p).source) :
    ∃ d : ℝ, 0 < d ∧ topFormCoefficient b A p (chartAt K p q) =
        d * topFormCoefficient b A q (chartAt K q q) := by
  obtain ⟨d,hd,he⟩ := centeredTopCoefficient_overlap b A p q hq
  refine ⟨d,?_,he⟩
  rw [hd]
  apply ho p q (chartAt K p q)
  rw [chartTransition_source]
  exact ⟨(chartAt K p).map_source hq,
    by rw [mem_preimage,(chartAt K p).left_inv hq]; exact mem_chart_source K q⟩

private theorem localTopCoeff_continuousAt (b : Basis (Fin 4) ℝ K) (A : Form K M 4)
    (hA : A.IsSmooth) (p : M) :
    ContinuousAt (fun q : M => topFormCoefficient b A p (chartAt K p q)) p := by
  let e := chartAt K p
  have h := (topFormCoefficient_isSmooth b A hA p).continuousOn
  exact (h.comp e.continuousOn (fun q hq => e.map_source hq)).continuousAt
    (e.open_source.mem_nhds (mem_chart_source K p))

/-- A nowhere-vanishing smooth top form has constant sign on the
connected manifold with its actual positively transitioning atlas.
The center chart may depend discontinuously on the point; continuity
is used only within each fixed chart, then transferred by positive Jacobians. -/
theorem centeredTopCoefficient_uniform_sign [ConnectedSpace M] (b : Basis (Fin 4) ℝ K)
    (ho : PositiveAtlas b M) (A : Form K M 4) (hA : A.IsSmooth)
    (hA₀ : ∀ p, A p ≠ 0) :
    (∀ p, 0 < topFormCoefficient b A p (chartAt K p p)) ∨
      (∀ p, topFormCoefficient b A p (chartAt K p p) < 0) := by
  let f : M → ℝ := fun p => topFormCoefficient b A p (chartAt K p p)
  have hf (p : M) : f p ≠ 0 := by
    intro hp
    apply hA₀ p
    let d := actualTangentFrameFour b p
    have h : A p d = 0 := (topFormCoefficient_center_eq_actualTangentFrameFour b A p).symm.trans hp
    apply ContinuousAlternatingMap.ext
    intro v
    have hv := DFunLike.congr_fun ((A p).toAlternatingMap.eq_smul_basis_det d) v
    change A p v = A p d * d.det v at hv
    rw [h,zero_mul] at hv
    exact hv
  let P : Set M := {p | 0 < f p}
  let N : Set M := {p | f p < 0}
  have hop : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have pc : topFormCoefficient b A p (chartAt K p p) ∈ Ioi (0 : ℝ) := hp
    have hNear := localTopCoeff_continuousAt b A hA p (isOpen_Ioi.mem_nhds pc)
    filter_upwards [hNear,(chartAt K p).open_source.mem_nhds (mem_chart_source K p)] with q hq hqs
    obtain ⟨d,hd,he⟩ := centeredTopCoefficient_pos_multiplier b ho A p q hqs
    change 0 < topFormCoefficient b A p (chartAt K p q) at hq
    rw [he] at hq
    exact (mul_pos_iff_of_pos_left hd).mp hq
  have hon : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have pc : topFormCoefficient b A p (chartAt K p p) ∈ Iio (0 : ℝ) := hp
    have hNear := localTopCoeff_continuousAt b A hA p (isOpen_Iio.mem_nhds pc)
    filter_upwards [hNear,(chartAt K p).open_source.mem_nhds (mem_chart_source K p)] with q hq hqs
    obtain ⟨d,hd,he⟩ := centeredTopCoefficient_pos_multiplier b ho A p q hqs
    change topFormCoefficient b A p (chartAt K p q) < 0 at hq
    rw [he] at hq
    change f q < 0
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hd.le hn)) hq
  have hPN : Pᶜ = N := by
    ext p
    change (¬0 < f p) ↔ f p < 0
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hf p),fun h => not_lt_of_ge h.le⟩
  have hPc : IsOpen Pᶜ := by rw [hPN]; exact hon
  have hP : IsClopen P := ⟨isOpen_compl_iff.mp hPc,hop⟩
  rcases isClopen_iff.mp hP with h | h
  · right
    intro p
    have hp : p ∉ P := by simp [h]
    have hpc : p ∈ Pᶜ := hp
    rw [hPN] at hpc
    exact hpc
  · left
    intro p
    have hm : p ∈ P := by rw [h]; exact mem_univ p
    exact hm

/-- A compatible four-dimensional metric/J structure makes the
literal symplectic square nowhere zero. Evaluation in each actual
unitary frame is exactly 2, not a postulated choice of orientation. -/
theorem compatibleSymplecticSquare_ne_zero (b : Basis (Fin 4) ℝ K)
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hg : IsCompatibleTriple w g J) (p : M) :
    formWedge b w.form w.form p ≠ 0 := by
  let Q : PositiveInnerProduct K := g.metric p
  let L : K →L[ℝ] K := J.endomorphism p
  let W : AlternatingFiber K 2 := w.form p
  have hg' (u v : K) : Q.bilinear u v = W ![u,L v] := hg p u v
  have hs (u : K) : L (L u) = -u := J.square_neg p u
  obtain ⟨c,hc,h0,h2⟩ := exists_metric_unitary_frame b Q L.toLinearMap hs
    (compatible_metric_skew Q L W hs hg')
  have hW := compatible_form_eq_frameOmega c Q L W hs hg' hc h0 h2
  intro hz
  have h := DFunLike.congr_fun hz (c : Fin 4 → K)
  change wedgeCAM b W W c = 0 at h
  rw [wedgeCAM_independent b c,hW,frame_omega_square_eval] at h
  norm_num at h

/-- On a connected compatible four-manifold one single choice of fixed
reference basis realizes the symplectic orientation throughout the
given positive atlas, reflecting the original frame once when necessary. -/
theorem exists_reference_frame_symplectic_orientation [ConnectedSpace M]
    (b : Basis (Fin 4) ℝ K) (ha : PositiveAtlas b M) (w : SymplecticForm K M)
    (g : SmoothRiemannianMetric K M) (J : AlmostComplexStructure K M)
    (hg : IsCompatibleTriple w g J) :
    ∃ c : Basis (Fin 4) ℝ K, PositiveAtlas c M ∧ HasSymplecticTangentOrientationFour c w.form := by
  let A := formWedge b w.form w.form
  have hA : A.IsSmooth := formWedge_isSmooth b w.form w.form w.isSymplectic.1 w.isSymplectic.1
  have hz : ∀ p, A p ≠ 0 := compatibleSymplecticSquare_ne_zero b w g J hg
  have orient (c : Basis (Fin 4) ℝ K)
      (h : ∀ p, 0 < topFormCoefficient c A p (chartAt K p p)) :
      HasSymplecticTangentOrientationFour c w.form := by
    intro p
    let d := actualTangentFrameFour c p
    let W : AlternatingFiber K 2 := w.form p
    have hA' : 0 < A p d :=
      (topFormCoefficient_center_eq_actualTangentFrameFour c A p) ▸ h p
    have hB : 0 < wedgeCAM b W W d := hA'
    have hW := wedgeCAM_independent d b W W
    have hD : 0 < wedgeCAM d W W d := by rw [hW]; exact hB
    exact hD
  rcases centeredTopCoefficient_uniform_sign b ha A hA hz with hp | hn
  · exact ⟨b,ha,orient b hp⟩
  · let c := b.adjustToOrientation (-b.orientation)
    have hco : c.orientation = -b.orientation := b.orientation_adjustToOrientation _
    have hdiff : b.orientation ≠ c.orientation := by
      rw [hco]
      exact Module.Ray.ne_neg_self _
    have hdet : b.det c < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun hh => hdiff ((b.orientation_eq_iff_det_pos c).mpr hh)))
        (b.isUnit_det c).ne_zero
    refine ⟨c,(positiveAtlas_change_frame b c).mp ha,orient c (fun p => ?_)⟩
    rw [topFormCoefficient_change_frame b c A]
    exact mul_pos_of_neg_of_neg (hn p) hdet

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- Even real first de Rham dimension for this compact connected
Kähler surface with a positively transitioning atlas. The symplectic
orientation is now derived, not an extra input. -/
theorem nativePositiveAtlasKahler_projectDeRhamOne_even_finrank
    (b : Basis (Fin 4) ℝ K) (ha : PositiveAtlas b M)
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J) :
    Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1)) := by
  obtain ⟨c,hca,hc⟩ := exists_reference_frame_symplectic_orientation b ha w g J hg
  exact nativeArbitraryFrameKahler_projectDeRhamOne_even_finrank c w g J hJ hg hc hca

/-- Odd actual real first de Rham dimension obstructs every compatible
Kähler triple offered on this compact connected positive atlas. -/
theorem nativePositiveAtlasOddDeRhamOne_noKahler
    (b : Basis (Fin 4) ℝ K) (ha : PositiveAtlas b M)
    (hodd : Odd (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1))) :
    ¬ ∃ (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
          (J : AlmostComplexStructure K M), J.IsIntegrable ∧ IsCompatibleTriple w g J := by
  rintro ⟨w,g,J,hJ,hg⟩
  exact (Nat.not_even_iff_odd.mpr hodd)
    (nativePositiveAtlasKahler_projectDeRhamOne_even_finrank b ha w g J hJ hg)

end GlobalOrientation

end CannasHarness.Smooth.Ch17NativeHodgeFrameIndependence
