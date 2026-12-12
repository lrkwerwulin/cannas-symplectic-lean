import CannasHarness.Chapter27ActualMomentFullRankFiberStep
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine Ch27NativeMomentRegularity Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- A_(m-1) to B_m in the source-dense branch. Kinematic rational
approximations are not assumed to lift: genuine original open image
patches give simultaneously attained endpoints on the exact same
actual lower fibre. Its connected height image fills the line
segment. Actual compact closure gives arbitrary endpoints. -/
theorem actual_original_dense_rank_B_induction_step :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      Dense {p : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p)} →
      (∀ (k : I → ℤ) (j : I) (_ : k j≠0) (ξ : CircleProductModel (OffPivot j) →L[ℝ] ℝ),
        IsPreconnected {p : M | integerTransposeCovector (integerPivotColumn k j) (μ p)=ξ}) →
      Convex ℝ (range μ) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hDense hLower
  let L := nativeCircleDualCoordinates (I := I)
  let f : M → I → ℝ := fun p => L (μ p)
  have hf : Continuous f := L.continuous.comp hμ.smooth.continuous
  have hClosed : IsClosed (range f) := (isCompact_range hf).isClosed
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  let G : (I → ℝ) × (I → ℝ) → I → ℝ := fun z => a • z.1+b • z.2
  have hG : Continuous G :=
    (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hZ : G (f p,f q) ∈ closure (range f) := by
    apply mem_closure_iff.mpr
    intro W hW hpq
    have hT : G ⁻¹' W ∈ 𝓝 (f p,f q) :=
      hG.continuousAt.preimage_mem_nhds (hW.mem_nhds hpq)
    obtain ⟨U,V,hU,hpU,hV,hqV,hUV⟩ := mem_nhds_prod_iff'.mp hT
    let U' := f ⁻¹' U
    let V' := f ⁻¹' V
    have hU' : IsOpen U' := hU.preimage hf
    have hV' : IsOpen V' := hV.preimage hf
    obtain ⟨u,hu,huD⟩ := hDense.inter_open_nonempty U' hU' ⟨p,hpU⟩
    obtain ⟨v,hv,hvD⟩ := hDense.inter_open_nonempty V' hV' ⟨q,hqV⟩
    obtain ⟨C,hC,hCn,hCU⟩ := actual_native_dual_coordinate_open_patch μ hμ.smooth u huD U' hU' hu
    obtain ⟨D,hD,hDn,hDV⟩ := actual_native_dual_coordinate_open_patch μ hμ.smooth v hvD V' hV' hv
    obtain ⟨k,j,hj,ξ,_hξ,p',q',_t,hp',hq',hpξ,hqξ,_hLine⟩ :=
      actual_original_open_patches_share_regular_lower_fiber U' V' C D hC hD
        ⟨_,hCn⟩ ⟨_,hDn⟩ ψ w μ hμ hCU hDV
    let P := fun z : M => integerTransposeCovector (integerPivotColumn k j) (μ z)
    let Q := {z : M | P z=ξ}
    let g : M → ℝ := fun z => f z j
    have hg : Continuous g := (continuous_apply j).comp hf
    have hP (z : M) (hz : P z=ξ) :
        integerPivotProjection k j (f z)=integerPivotProjection k j (f p') := by
      rw [← native_pivot_transpose_coordinate_exact k j (μ z),
          ← native_pivot_transpose_coordinate_exact k j (μ p')]
      exact congrArg (nativeCircleDualCoordinates (I := OffPivot j)) (hz.trans hpξ.symm)
    have hQ : IsPreconnected Q := hLower k j hj ξ
    have hgQ : Convex ℝ (g '' Q) :=
      convex_iff_ordConnected.mpr (hQ.image g hg.continuousOn).ordConnected
    obtain ⟨r,hr,hrg⟩ := hgQ ⟨p',hpξ,rfl⟩ ⟨q',hqξ,rfl⟩ ha hb hab
    have hGP : integerPivotProjection k j (G (f p',f q'))=integerPivotProjection k j (f p') := by
      change integerPivotProjection k j (a•f p'+b•f q')=integerPivotProjection k j (f p')
      rw [map_add,map_smul,map_smul,hP q' hqξ,← add_smul,hab,one_smul]
    have hEq : f r=G (f p',f q') :=
      actual_pivot_projection_and_pivot_injective k j hj ((hP r hr).trans hGP.symm) hrg
    exact ⟨G (f p',f q'),hUV ⟨hp',hq'⟩,⟨r,hEq⟩⟩
  obtain ⟨r,hr⟩ := hClosed.closure_subset hZ
  refine ⟨r,L.injective ?_⟩
  change f r=L (a • μ p+b • μ q)
  rw [map_add,map_smul,map_smul]
  exact hr

#print axioms actual_original_dense_rank_B_induction_step
end CannasHarness.Smooth.Ch27HigherRank
