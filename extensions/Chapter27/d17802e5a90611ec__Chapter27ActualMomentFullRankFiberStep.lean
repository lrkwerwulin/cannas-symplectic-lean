import CannasHarness.Chapter27ActualPivotLineUniqueBands
import CannasHarness.Chapter27ActualConstrainedBandConnected
import CannasHarness.Chapter27ActualFullRankSourceDensity
import CannasHarness.Chapter27ActualNativeRegularSourceImagePatch
import CannasHarness.Chapter27ActualCompactDisconnectedFiberTrap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine Ch27NativeMomentRegularity Ch27IntegerSubtorus Ch27ActualRegularLeaf
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The source-density branch of the actual A_(m-1) to A_m proof.
A disconnected original fibre would trap a whole true nearby band
between two disjoint open sets. Actual native regular patches, integer
line selection, true lower connectedness, and verified constrained
height-band connectedness contradict the trap. The lower-rank
connected-fibre premise is the explicit induction hypothesis. -/
theorem actual_original_dense_rank_A_induction_step :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      Dense {p : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p)} →
      (∀ (k : I → ℤ) (j : I) (_ : k j≠0) (ξ : CircleProductModel (OffPivot j) →L[ℝ] ℝ),
        IsPreconnected {p : M | integerTransposeCovector (integerPivotColumn k j) (μ p)=ξ}) →
      ∀ η : CircleProductModel I →L[ℝ] ℝ, IsPreconnected (μ ⁻¹' ({η} : Set _)) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hDense hLower η
  let L := nativeCircleDualCoordinates (I := I)
  let f : M → I → ℝ := fun p => L (μ p)
  have hf : Continuous f := L.continuous.comp hμ.smooth.continuous
  have hF : μ ⁻¹' ({η} : Set _) = f ⁻¹' ({L η} : Set _) := by
    ext x
    exact ⟨fun eq => mem_singleton_iff.mpr (congrArg L (mem_singleton_iff.mp eq)),
      fun eq => mem_singleton_iff.mpr (L.injective (mem_singleton_iff.mp eq))⟩
  rw [hF]
  by_contra hN
  obtain ⟨U,V,hU,hV,hUV,B,hB,hBC,_hη,hCov,hUn,hVn⟩ :=
    actual_compact_disconnected_fiber_convex_trap f hf (L η) hN
  let U' := U∩f ⁻¹' B
  let V' := V∩f ⁻¹' B
  have hU' : IsOpen U' := hU.inter (hB.preimage hf)
  have hV' : IsOpen V' := hV.inter (hB.preimage hf)
  obtain ⟨p₀,hp₀,hpR⟩ := hDense.inter_open_nonempty U' hU' hUn
  obtain ⟨q₀,hq₀,hqR⟩ := hDense.inter_open_nonempty V' hV' hVn
  obtain ⟨C,hC,hCn,hCU⟩ := actual_native_dual_coordinate_open_patch μ hμ.smooth p₀ hpR U' hU' hp₀
  obtain ⟨D,hD,hDn,hDV⟩ := actual_native_dual_coordinate_open_patch μ hμ.smooth q₀ hqR V' hV' hq₀
  obtain ⟨k,j,hj,ξ,hξ,p,q,_t,hp,hq,hpξ,hqξ,_hLine⟩ :=
    actual_original_open_patches_share_regular_lower_fiber U' V' C D hC hD
      ⟨_,hCn⟩ ⟨_,hDn⟩ ψ w μ hμ hCU hDV
  let A := integerPivotColumn k j
  let P := fun x => integerTransposeCovector A (μ x)
  let X : CircleProductModel I := Pi.single j circleCoordinateOne
  let g : M → ℝ := fun x => μ x X
  have hPc := actual_lower_moment_contMDiff A μ hμ.smooth
  have hg : Continuous g := (hμ.smooth.clm_apply contMDiff_const).continuous
  have hQ : IsConnected {r : M | P r=ξ} := ⟨⟨p,hpξ⟩,hLower k j hj ξ⟩
  have hLev := actual_original_connected_regular_lower_leaf_height_levels A ψ w μ hμ X ξ hξ hQ
  have hBand := actual_connected_constrained_height_band P hPc.continuous g hg ξ hQ hLev p q hpξ hqξ
  let C₀ := {r : M | P r=ξ ∧ g r∈Icc (min (g p) (g q)) (max (g p) (g q))}
  have hImage (r : M) (hr : r∈C₀) : f r∈B := by
    have hProject (z : M) (hz : P z=ξ) :
        integerPivotProjection k j (f z)=integerPivotProjection k j (f p) := by
      rw [← native_pivot_transpose_coordinate_exact k j (μ z),
          ← native_pivot_transpose_coordinate_exact k j (μ p)]
      exact congrArg (nativeCircleDualCoordinates (I := OffPivot j)) (hz.trans hpξ.symm)
    exact actual_pivot_height_between_inside_convex_segment k j hj
      (hProject q hqξ) (hProject r hr.1) hr.2 B hBC hp.2 hq.2
  have hCover : C₀⊆U∪V := fun r hr => hCov (hImage r hr)
  have hHitU : (C₀∩U).Nonempty := ⟨p,⟨hpξ,min_le_left _ _,le_max_left _ _⟩,hp.1⟩
  have hHitV : (C₀∩V).Nonempty := ⟨q,⟨hqξ,min_le_right _ _,le_max_right _ _⟩,hq.1⟩
  obtain ⟨r,hr⟩ := hBand.isPreconnected U V hU hV hCover hHitU hHitV
  exact disjoint_left.mp hUV hr.2.1 hr.2.2

#print axioms actual_original_dense_rank_A_induction_step
end CannasHarness.Smooth.Ch27HigherRank
