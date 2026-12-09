import CannasHarness.CodexAIGCChapter30NativeIFTWeightedCutoffFamily
import CannasHarness.CodexAIGCChapter30NativeCutoffDominated
import CannasHarness.CodexAIGCChapter30NativeWeightedFiniteExcision
import CannasHarness.CodexAIGCChapter30NativeWeightedResidueNoClosure

/-! True compact excision on computed weighted IFT charts. The
genuinely defined primitive shells converge as a sum without an ambient
extension assumption; identifying their numeric residue separately uses
only a germ of local primitive matching to smooth invariant coefficients. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter MeasureTheory Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [CompactSpace M] [Fintype ι] in
theorem weightedReferenceMeasure_noAtoms (b : Basis (Fin (m+1) × Fin 2) ℝ E) :
    NoAtoms (weightedReferenceMeasure b) := by
  refine ⟨fun x => ?_⟩
  let L := nativeWeightedReference b
  change Measure.map L volume {x} = 0
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)]
  have H : L ⁻¹' ({x} : Set E) = {L.symm x} := by
    ext y
    change L y = x ↔ y = L.symm x
    exact (L.eq_symm_apply).symm
  rw [H,measure_singleton]

/-- The compact top integral is exactly the limit of the negated sum of
the literal weighted Euclidean corrections. No choice of a globally
closed ambient model extension enters either the integrands or the proof. -/
theorem genuineWeightedExcision_shellSum_tendsto
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (U : TopologicalSpace.Opens M) (hfixed : (U : Set M)ᶜ = range p)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (β : Form E U (m*2+1)) (hβ : β.IsSmooth)
    (α : Form E M ((m*2+1)+1)) (hα : α.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := E) (Subtype.val : U → M) α) :
    Tendsto
      (fun ε => -(∑ i, ∫ z : Model (m+1), squaredRadialCorrectionCoeff (flatSquaredScaledCutoff ε)
        (Form.pullback (E := Model (m+1)) (C i).chart.symm (nativeOpenFormExtend U β)) z))
      (𝓝[>] (0 : ℝ))
      (𝓝 (compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m)) α)) := by
  let μ := weightedReferenceMeasure b₀
  let b := b₀.reindex (weightedShellIndex m)
  letI : NoAtoms μ := weightedReferenceMeasure_noAtoms b₀
  obtain ⟨P⟩ := iftWeightedCutoffFamily_exists U C hfixed hdisj
  have hfinite : ((U : Set M)ᶜ).Finite := hfixed.symm ▸ finite_range p
  have hF : Tendsto (fun ε : ℝ => compactTopIntegral μ b (weightForm (P.χ ε) α))
      (𝓝[>] (0:ℝ)) (𝓝 (compactTopIntegral μ b α)) := by
    apply compactTopIntegral_tendsto_removeFinite b α hα hfinite P.χ
      (Eventually.of_forall P.smooth) (Eventually.of_forall P.bounds)
    intro x hx
    have hxU : x ∈ U := show x ∈ (U : Set M) from not_not.mp hx
    have H : (fun ε : ℝ => P.χ ε x) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := P.eventually_one x hxU
    exact tendsto_const_nhds.congr' H.symm
  apply hF.congr'
  filter_upwards [P.compatibility,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε H hε
  obtain ⟨hball,hcut,hoff⟩ := H
  exact compactTopIntegral_genuineWeightedCutoff C ho U β hβ α hα hd hε (P.χ ε)
    (P.smooth ε) (P.support ε) hdisj hball hcut hoff

/-- In the same genuine weighted IFT charts, the numerical residue
formula follows under a genuine germ match to smooth invariant
model coefficients. There is no global Cartan-closure hypothesis on
those model coefficients, nor any equality of the IFT chart with chartAt. -/
theorem genuineWeightedExcision_withMatchedLocalGerms
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (U : TopologicalSpace.Opens M) (hfixed : (U : Set M)ᶜ = range p)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (β : Form E U (m*2+1)) (hβ : β.IsSmooth)
    (α : Form E M ((m*2+1)+1)) (hα : α.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := E) (Subtype.val : U → M) α)
    (A : ∀ i, NativeEvenInvariantForms (blockAction (C i).weights))
    (hmatch : ∀ i, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ closedBall (0 : Model (m+1)) δ,
      Form.pullback (E := Model (m+1)) (C i).chart.symm (nativeOpenFormExtend U β) z =
        nativeOpenFormExtend (Moving (C i).weights)
          (actualWeightedPrimitive (C i).weights (C i).nonzero_weights (A i)) z) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m)) α =
      ∑ i, ambientZeroCoeff (fun k => ((A i) k).val) *
        ((2*Real.pi)^(m+1) / ∏ j, ((C i).weights j : ℝ)) := by
  classical
  let Z := fun i => Form.pullback (E := Model (m+1)) (C i).chart.symm (nativeOpenFormExtend U β)
  let W := fun i => nativeOpenFormExtend (Moving (C i).weights)
    (actualWeightedPrimitive (C i).weights (C i).nonzero_weights (A i))
  let L := 𝓝[>] (0:ℝ)
  choose δ hδ hlocal using hmatch
  have hsmall : ∀ᶠ ε : ℝ in L, ∀ i, 2*ε ≤ δ i := by
    rw [Filter.eventually_all]
    intro i
    have hi := div_pos (hδ i) (by norm_num : (0:ℝ)<2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with ε he
    change ε < δ i / 2 at he
    linarith
  have hEq : (fun ε : ℝ => -(∑ i, ∫ z : Model (m+1), squaredRadialCorrectionCoeff
      (flatSquaredScaledCutoff ε) (Z i) z)) =ᶠ[L]
      (fun ε : ℝ => -(∑ i, ∫ z : Model (m+1), squaredRadialCorrectionCoeff
        (flatSquaredScaledCutoff ε) (W i) z)) := by
    filter_upwards [hsmall,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε H hε
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext z
    by_cases hz : z ∈ closedBall (0 : Model (m+1)) (2*ε)
    · have h := hlocal i z ((closedBall_subset_closedBall (H i)) hz)
      change Z i z = W i z at h
      unfold squaredRadialCorrectionCoeff
      exact congrArg (fun B => wedgeCovector _ B (sphereAmbientBasis m)) h
    · rw [flatShellCoeff_zero_off_closedBall hε (Z i) hz,
        flatShellCoeff_zero_off_closedBall hε (W i) hz]
  have h1 := genuineWeightedExcision_shellSum_tendsto C ho U hfixed hdisj β hβ α hα hd
  have h2 := (tendsto_finsetSum Finset.univ fun i _ =>
    actualWeightedCorrection_integral_tendsto_smooth (C i).weights (C i).nonzero_weights (A i)).neg
  have h := tendsto_nhds_unique (h1.congr' hEq) h2
  simpa only [← Finset.sum_neg_distrib,neg_mul,neg_neg] using h

end CannasHarness.Smooth.NativeCartanExcision
