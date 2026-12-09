import CannasHarness.CodexAIGCChapter30NativeIFTChartLocalCoefficients

/-! The actual finite sum of compact shell corrections in genuinely
constructed weighted charts. Compact support, not Cartan closure of
auxiliary model coefficients, controls this integral identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
open Set Filter Function Module MeasureTheory Metric
open ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

section Extension
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A smooth form on an open carrier that vanishes off a closed subset
inside that carrier extends smoothly by literal zero. -/
theorem nativeOpenFormExtend_isSmooth_of_closedSupport
    (U : TopologicalSpace.Opens M) {k : ℕ} (β : Form E U k) (hβ : β.IsSmooth)
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U)
    (hz : ∀ x : U, x.val ∉ K → β x = 0) :
    (nativeOpenFormExtend U β).IsSmooth := by
  let B := nativeOpenFormExtend U β
  have hR : Form.pullback (E := E) (Subtype.val : U → M) B = β := nativeOpenFormExtend_restrict U β
  have hB0 (x : M) (hx : x ∉ K) : B x = 0 := by
    by_cases h : x ∈ U
    · let xu : U := ⟨x,h⟩
      have H := nativeOpenFormExtend_apply U β xu
      change B x = β xu at H
      exact H.trans (hz xu hx)
    · exact nativeOpenFormExtend_off U β h
  apply nativeFormSmooth_of_chartCentres
  intro p
  let c := chartAt E p
  let y := c p
  by_cases hp : p ∈ U
  · let pu : U := ⟨p,hp⟩
    let d := chartAt E pu
    have hy : y ∈ d.target := d.map_source (mem_chart_source E pu)
    have HS := (hβ pu y hy).contDiffAt (d.open_target.mem_nhds hy)
    apply HS.congr_of_eventuallyEq
    filter_upwards [d.open_target.mem_nhds hy] with z hz
    have he := nativeOpenPullback_inChart U B pu hz
    rw [hR] at he
    exact he.symm
  · have hpn : p ∉ K := fun h => hp (hKU h)
    have hy : y ∈ c.target := c.map_source (mem_chart_source E p)
    have hpn' : c.symm y ∉ K := by rwa [c.left_inv (mem_chart_source E p)]
    have hnear : ∀ᶠ z in 𝓝 y, c.symm z ∉ K :=
      (c.continuousAt_symm hy).eventually (hK.isOpen_compl.mem_nhds hpn')
    apply (contDiffAt_const (c := (0 : NativeAlt E k))).congr_of_eventuallyEq
    filter_upwards [hnear] with z h
    exact inChart_eq_zero B p (hB0 _ h)

/-- Smoothness of the actual cutoff correction needs only the local
smooth primitive and compact cutoff support, not a global primitive
equation or closed extension of the weighted model. -/
theorem nativeCutoffCorrection_isSmooth_from_support {k : ℕ}
    (U : TopologicalSpace.Opens M) (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (hU : tsupport χ ⊆ U) (β : Form E U k) (hβ : β.IsSmooth) :
    (nativeCutoffCorrection U χ β).IsSmooth := by
  let f := χ ∘ (Subtype.val : U → M)
  let B := nativeWedgeOne (nativeCutoffDifferential (E := E) f) β
  have hB : B.IsSmooth := nativeWedgeOne_isSmooth _ _
    (nativeExteriorDerivative_isSmooth _ (nativeFunctionForm_isSmooth f (hχ.comp contMDiff_subtype_val))) hβ
  apply nativeOpenFormExtend_isSmooth_of_closedSupport U B hB isClosed_closure hU
  intro q hq
  have hnear : ∀ᶠ x in 𝓝 q.val, χ x = (0 : ℝ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with x h
    by_contra h'
    exact h (subset_tsupport χ h')
  exact (nativeOpenFormExtend_apply U B q).symm.trans
    (nativeCutoffCorrection_zero_of_eventually_constant U hχ β hnear)

end Extension
end CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

open CannasHarness.Smooth.NativeCutoffStokes
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)

/-- Sum the actual shell integrals of the original cutoff correction
using genuine computed weighted charts, mixed with the original atlas
by change of variables. No model primitive is required to be globally
smooth or closed in this fixed-cutoff identity. -/
theorem compactTopIntegral_genuineWeightedFiniteShells
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (U : TopologicalSpace.Opens M) (β : Form E U (m*2+1)) (hβ : β.IsSmooth)
    {ε : ℝ} (hε : 0 < ε)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (hχU : tsupport χ ⊆ U)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (hball : ∀ i, closedBall (0 : Model (m+1)) (2*ε) ⊆ (C i).chart.target)
    (hcut : ∀ i x, x ∈ (C i).chart.source → χ x = flatWeightedShellCutoff ε ((C i).chart x))
    (hoff : ∀ x ∉ ⋃ i, (C i).chart.symm '' closedBall (0 : Model (m+1)) (2*ε),
      ∀ᶠ y in 𝓝 x, χ y = (1 : ℝ))
    (A : ι → Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (hprim : ∀ i z, z ∈ (C i).chart.target →
      Form.pullback (E := Model (m+1)) (C i).chart.symm (nativeOpenFormExtend U β) z = A i z) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
      (nativeCutoffCorrection U χ β) =
      ∑ i, ∫ z : Model (m+1), squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε) (A i) z := by
  classical
  let W := nativeCutoffCorrection U χ β
  let V := fun i => (⟨(C i).chart.source,(C i).chart.open_source⟩ : TopologicalSpace.Opens M)
  let K := fun i => (C i).chart.symm '' closedBall (0 : Model (m+1)) (2*ε)
  let μ := weightedReferenceMeasure b₀
  let b := b₀.reindex (weightedShellIndex m)
  have hW : W.IsSmooth := nativeCutoffCorrection_isSmooth_from_support U χ hχ hχU β hβ
  have hK (i : ι) : IsCompact (K i) := (isCompact_closedBall _ _).image_of_continuousOn
    ((C i).chart.continuousOn_symm.mono (hball i))
  have hKV (i : ι) : K i ⊆ V i := by
    rintro x ⟨z,hz,rfl⟩
    exact (C i).chart.map_target (hball i hz)
  have hW0 : ∀ x ∉ ⋃ i, K i, W x = 0 := fun x hx =>
    nativeCutoffCorrection_zero_of_eventually_constant U hχ β (hoff x hx)
  obtain ⟨B,hB,hB0,hBV,hSum⟩ := nativeForm_disjointChartSplit W hW V K
    (fun i => (hK i).isClosed) hKV hdisj hW0
  let P (i : ι) : SmoothForms (E := E) (M := M) ((m*2+1)+1) := ⟨B i,hB i⟩
  have hS : (∑ i, P i) = (⟨W,hW⟩ : SmoothForms (E := E) (M := M) ((m*2+1)+1)) := by
    apply Subtype.ext
    simpa [P,AddSubmonoidClass.coe_finsetSum] using hSum
  have H := congrArg (compactTopIntegralLinear (M := M) μ b) hS
  rw [_root_.map_sum] at H
  change (∑ i, compactTopIntegral μ b (B i)) = compactTopIntegral μ b W at H
  change compactTopIntegral μ b W = _
  rw [← H]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (C i).compactTopIntegral_weightedShell ho U β hε χ hχ (B i) (hB i)
    (hBV i) (hcut i) (hball i) (hB0 i) (A i) (hprim i)

end CannasHarness.Smooth.NativeCartanExcision
