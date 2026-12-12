import CannasHarness.Chapter27ActualHW21OriginalRealMetricHessian
import CannasHarness.Chapter27ActualHW21OriginalSubgroupSymplecticComponents

/-! Assemble the author's arbitrary-real Morse–Bott moment-component
assertion on the true closed embedded connected critical manifolds. Their
forms are the actual pullbacks and their tangent images are the metric
Hessian kernels. Both signed Morse dimensions are even at every point. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21HessianEven
open Ch27HW21RealHessian Ch27HW21ArbitraryFixed Ch27HW21OriginalFixed Ch06RiemannianCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [CompactSpace M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CPD" => PartialDiffeomorph IM IM M E ∞
local notation "JM" => ((p : M) → TangentSpace IM p →L[ℝ] TangentSpace IM p)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Finiteness is proved for the actual connected components, since the
actual fixed set is compact and its actual components are open in it. -/
theorem hw21ActualFixedComponents_finite (ψ : SmoothAction D T E M) (G : Subgroup T) :
    (Set.range (connectedComponent : HW21OriginalFix ψ G → Set (HW21OriginalFix ψ G))).Finite := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Q := HW21OriginalFix ψ G
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp (hw21SubgroupFix_closed ψ G).isCompact
  have hCov : (univ : Set Q) ⊆ ⋃ p : Q, connectedComponent p :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_connectedComponent⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : Q → Set Q)
    (hw21FixedComponent_open ψ G) hCov
  apply ((Finset.finite_toSet s).image (connectedComponent : Q → Set Q)).subset
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq,hqp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨q,hq,connectedComponent_eq hqp⟩

/-- The zero and signed subspaces form a direct real splitting, not
merely a declaration of signed dimensions. The zero space is kept
distinct from every nonzero eigenvalue. -/
theorem hw21ActualHessian_directSplit (g : LinearMap.BilinForm ℝ E) (S : E →ₗ[ℝ] E)
    (hSym : ∀ u v : E, g u v = g v u) (hPos : ∀ u : E,u ≠ 0 → 0 < g u u)
    (hSelf : ∀ u v : E,g (S u) v = g u (S v)) :
    IsCompl S.ker (hw21HessianPositive S ⊔ hw21HessianNegative S) ∧
      Disjoint (hw21HessianPositive S) (hw21HessianNegative S) := by
  let P := hw21HessianPositive S
  let N := hw21HessianNegative S
  have h0 : hw21HessianSpectralBand S {0} = S.ker := by
    rw [hw21Hessian_singletonBand,zero_smul,sub_zero]
  have dP : Disjoint ({0} : Set ℝ) (Ioi 0) := Set.disjoint_singleton_left.mpr (by simp)
  have dN : Disjoint ({0} : Set ℝ) (Iio 0) := Set.disjoint_singleton_left.mpr (by simp)
  have dPN : Disjoint (Ioi (0:ℝ)) (Iio 0) := Set.disjoint_left.mpr fun a ha hb =>
    (lt_asymm (show 0 < a from ha) (show a < 0 from hb))
  have hKP (u : E) (hu : u ∈ S.ker) : P ≤ (g u).ker := by
    intro v hv
    exact hw21HessianSpectralBand_orthogonal g S hSelf {0} (Ioi 0) dP u (h0.symm ▸ hu) v hv
  have hKN (u : E) (hu : u ∈ S.ker) : N ≤ (g u).ker := by
    intro v hv
    exact hw21HessianSpectralBand_orthogonal g S hSelf {0} (Iio 0) dN u (h0.symm ▸ hu) v hv
  have hV (u : E) (hz : g u u = 0) : u = 0 := by
    by_contra he
    have h := hPos u he
    rw [hz] at h
    exact (lt_irrefl _ h)
  have hd : Disjoint S.ker (P ⊔ N) :=
    Submodule.disjoint_def.mpr fun u hK hS => hV u (sup_le (hKP u hK) (hKN u hK) hS)
  have hPN : Disjoint P N := Submodule.disjoint_def.mpr fun u hu hv =>
    hV u (hw21HessianSpectralBand_orthogonal g S hSelf (Ioi 0) (Iio 0) dPN u hu u hv)
  have hSup := hw21Hessian_spectralSplit g S hSym hPos hSelf
  exact ⟨⟨hd,codisjoint_iff.mpr (by simpa only [sup_assoc] using hSup)⟩,hPN⟩

/-- Every literal real Lie direction gives the stated original
Morse–Bott geometry. At each original point the same genuine metric
Hessian gives the inclusion tangent, signed splitting and parity. -/
theorem hw21OriginalRealMoment_morseBott (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ) :
    ∃ (J : JM) (g : SmoothRiemannianMetric E M),
      (∀ p : M, ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v)) ∧
      ∀ X : D, ∃ x : K → ℝ, actualStockPeriodExponentialJet x = X ∧
        ContMDiff IM IR ∞ (fun q : M => μ q X) ∧
        let G := hw21RealClosureGroup x
        {p : M | (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0} = hw21SubgroupFix ψ G ∧
        (Set.range (connectedComponent : HW21OriginalFix ψ G → Set (HW21OriginalFix ψ G))).Finite ∧
        letI : CompleteSpace E := FiniteDimensional.complete ℝ E
        ∀ p : HW21OriginalFix ψ G,
          let F := HW21FixedSpace ψ G p.val
          let Cc := HW21FixedComponent ψ G p
          letI := hw21ComponentChartedSpace ψ G p
          letI := hw21Component_isManifold ψ G p
          let i := hw21ComponentInclusion ψ G p
          Even (Module.finrank ℝ F) ∧ Topology.IsClosedEmbedding i ∧ ContMDiff 𝓘(ℝ,F) IM ∞ i ∧
          (∃ wC : SymplecticForm F Cc, wC.form = Form.pullback (E := F) i w.form) ∧
          ∀ q : Cc, Function.Injective (mfderiv 𝓘(ℝ,F) IM i q) ∧
            ∃ C : CPD, HW21ActualMetricHessianAt ψ μ x q.val.val J g C ∧
            let S := (hw21OriginalRealMetricHessian ψ x q.val.val J).toLinearMap
            S.ker = (mfderiv 𝓘(ℝ,F) IM i q).toLinearMap.range ∧
            IsCompl S.ker (hw21HessianPositive S ⊔ hw21HessianNegative S) ∧
            Disjoint (hw21HessianPositive S) (hw21HessianNegative S) ∧
            Even (Module.finrank ℝ (hw21HessianPositive S)) ∧ Even (Module.finrank ℝ (hw21HessianNegative S)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨J,g,_hJ,hg,hSpec⟩ := hw21OriginalRealMoment_evenSpectra ψ w μ hψ hμ
  refine ⟨J,g,hg,?_⟩
  intro X
  obtain ⟨x,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
  let G := hw21RealClosureGroup x
  have hCrit (p : HW21OriginalFix ψ G) :
      (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p.val : E →L[ℝ] ℝ) = 0 :=
    (hw21RealMomentCritical_actual ψ w μ hμ x p.val).mpr p.property
  refine ⟨x,rfl,hμ.smooth.clm_apply contMDiff_const,hw21RealMomentCritical_set ψ w μ hμ x,
    hw21ActualFixedComponents_finite ψ G,?_⟩
  intro p
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  obtain ⟨_C₀,hC₀,hEven,_,_,_,_⟩ := hSpec x p.val (hCrit p)
  have hEven' : Even (Module.finrank ℝ (HW21FixedSpace ψ G p.val)) := by
    change Even (Module.finrank ℝ (hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p.val))
    rw [← hC₀.kernel_exact]
    exact hEven
  refine ⟨hEven',hw21ComponentInclusion_isClosedEmbedding ψ G p,hw21ComponentInclusion_contMDiff ψ G p,
    ⟨hw21OriginalFixedComponentSymplecticForm ψ G w hψ p,hw21OriginalFixedComponent_form_eq_originalPullback ψ G w hψ p⟩,?_⟩
  intro q
  obtain ⟨C,hC,_,hNeg,hPos,_,_⟩ := hSpec x q.val.val (hCrit q.val)
  have h := hw21ActualHessian_directSplit (E := E) (g.metric q.val.val).bilinear
    (hw21OriginalRealMetricHessian ψ x q.val.val J).toLinearMap (g.metric q.val.val).symmetric
    (g.metric q.val.val).positive hC.selfAdjoint
  exact ⟨hw21ComponentInclusion_mfderiv_injective ψ G p q,C,hC,
    hC.kernel_exact.trans (hw21ComponentInclusion_mfderiv_range ψ G p q).symm,
    h.1,h.2,hPos,hNeg⟩

#print axioms hw21ActualFixedComponents_finite
#print axioms hw21ActualHessian_directSplit
#print axioms hw21OriginalRealMoment_morseBott
end CannasHarness.Smooth.Ch27HW21HessianEven
