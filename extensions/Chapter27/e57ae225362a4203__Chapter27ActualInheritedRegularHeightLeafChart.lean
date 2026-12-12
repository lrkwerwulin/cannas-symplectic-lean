import CannasHarness.Chapter27ActualNativeFullProjectionChart
import CannasHarness.Chapter27ActualProjectionLeafChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14500000

noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

section Predicate
variable {Q : Type*} [TopologicalSpace Q]

/-- Genuine regular scalar chart on the same inherited constraint fibre. -/
def HasInheritedRegularHeightChart (f : Q → ℝ) (p : Q) : Prop :=
  ∃ (K : Type) (aK : NormedAddCommGroup K),
    letI := aK
    ∃ (sK : NormedSpace ℝ K),
      letI := sK
      ∃ d : OpenPartialHomeomorph Q (ℝ × K),
        p∈d.source ∧ d p=0 ∧ ∀ q∈d.source, f q=f p+(d q).1

end Predicate

section Geometry
variable {M Y : Type*} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- If the height derivative is nonzero on the actual lower constraint
kernel, simultaneously straighten the true lower constraint and the
true scalar. Restricting the genuine ambient projection chart gives a
genuine regular height chart in the inherited fibre, not just a
linearized picture or a supplied local submersion. -/
theorem actual_original_inherited_leaf_regular_height_chart
    (P : M → Y) (hP : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ P)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : M)
    (hFull : Surjective (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) P p))
    (hNonzero : ∃ v : E, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) P p v=0 ∧
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p v≠0) :
    HasInheritedRegularHeightChart
      (fun q : {q : M // P q=P p} => f (q : M)) ⟨p,rfl⟩ := by
  let D : E →L[ℝ] Y := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) P p
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p
  let A := D.prod B
  let K := LinearMap.ker A.toLinearMap
  let c := chartAt E p
  let φ := extChartAt 𝓘(ℝ,E) p
  let x := φ p
  let g : E → Y × ℝ := fun v => (P (φ.symm v),f (φ.symm v))
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpC
  have hpEq : φ.symm x=p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hGC : ContDiffOn ℝ ∞ g φ.target := ((hP.prodMk_space hf).comp_contMDiffOn hi).contDiffOn
  have hG : HasFDerivAt g A x :=
    (actual_extChart_inverse_derivative_at_center P hP p).prodMk
      (actual_extChart_inverse_derivative_at_center f hf p)
  have hA : Surjective A := actual_constraint_scalar_pair_surjective D hFull B hNonzero
  obtain ⟨a,ha,ha0,hEq⟩ := actual_full_rank_euclidean_projection_chart g x φ.target hO hx hGC A hG hA
  let L := ContinuousLinearEquiv.prodAssoc ℝ Y ℝ K
  let b := L.toHomeomorph.toOpenPartialHomeomorph
  let e := c.trans (a.trans b)
  have he : p∈e.source := ⟨mem_chart_source E p,⟨ha,mem_univ _⟩⟩
  have he0 : e p=0 := by
    change L (a x)=0
    rw [ha0,map_zero]
  have hEq' (q : M) (hq : q∈e.source) :
      (e q).1=P q-P p ∧ (e q).2.1=f q-f p := by
    have hqC : q∈φ.source := by
      rw [show φ.source=c.source from extChartAt_source 𝓘(ℝ,E) p]
      exact hq.1
    have hgq := hEq (φ q)
    change (a (φ q)).1 = (P (φ.symm (φ q)),f (φ.symm (φ q))) -
      (P (φ.symm x),f (φ.symm x)) at hgq
    rw [φ.left_inv hqC,hpEq] at hgq
    exact ⟨congrArg Prod.fst hgq,congrArg Prod.snd hgq⟩
  have hProj (q : M) (hq : q∈e.source) : P q=P p ↔ (e q).1=0 := by
    rw [(hEq' q hq).1]
    exact sub_eq_zero.symm
  obtain ⟨d,hd,_hdt,hde⟩ := actual_projection_ambient_to_inherited_leaf P p e hProj
  refine ⟨K,inferInstance,inferInstance,d,?_,?_,?_⟩
  · rw [hd]
    exact he
  · exact (hde ⟨p,rfl⟩).trans (congrArg Prod.snd he0)
  · intro q hq
    have hqa : (q : M)∈e.source := by rw [hd] at hq; exact hq
    have hd1 := congrArg Prod.fst (hde q)
    change f (q : M)=f p+(d q).1
    rw [hd1,(hEq' (q : M) hqa).2]
    ring

end Geometry

#print axioms actual_original_inherited_leaf_regular_height_chart
end CannasHarness.Smooth.Ch27ActualRegularLeaf
