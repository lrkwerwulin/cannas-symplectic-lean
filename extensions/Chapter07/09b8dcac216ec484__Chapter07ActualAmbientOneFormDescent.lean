import CannasHarness.Chapter07ModelRelativeOverlapPotentials
import CannasHarness.Chapter07ActualConvexCoverLocalPrimitives

/-! A complete global primitive on the true open ambient
neighborhood, obtained from the compatible local convex-cover
presentation. Neither the global form nor a matching chart
representative is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Chapter07ActualAmbientOneFormDescent
open Chapter07SpatialDifferentialModelBridge Chapter07ModelRelativeOverlapPotentials
open CannasHarness.Smooth.Ch07ActualManifoldScalarDifferential
open CannasHarness.Smooth.Ch07ActualNativeEdgeCocycleDescent
open Chapter07ActualParametricScalarPrimitive Chapter07ActualFiniteCechPrimitiveChoice
variable {E : Type} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "dₓ" => spatialDifferential (E:=E)

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem totalizedOverlap_ModelDifferential {U : ι→Set E} {s : Set ℝ}
    (A : ι→ℝ×E→A₁) (G : Edge U→ℝ×E→ℝ)
    (hDG : ∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
      HasFDerivAt (fun y=>G e (t,y)) (asCovector (A e.1.2 (t,x))-asCovector (A e.1.1 (t,x))) x)
    (i j : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈U i∩U j) :
    (show A₁ from dₓ (totalizeOverlap U G i j) t x)=A j (t,x)-A i (t,x) := by
  let e : Edge U := ⟨(i,j),⟨x,hx⟩⟩
  rw [show totalizeOverlap U G i j=G e from totalizeOverlap_edge U G e,modelSpatialDifferential_eq]
  rw [(hDG e t ht x hx).fderiv,map_sub,asOne_asCovector,asOne_asCovector]

/-- The actual corrected Cech family yields ONE globally jointly smooth
one-form on the given ambient open neighborhood V, with literal dL=B
there. Smoothness and equations are needed only on s, not outside it. -/
theorem exists_smooth_ambient_primitive_from_corrected_overlap
    (s : Set ℝ) (hs : IsClosed s) (hsD : UniqueDiffOn ℝ s)
    (K V : Set E) (hK : IsClosed K) (hV : IsOpen V) (hVK : V⊆K)
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hKU : K⊆⋃i,U i)
    (B : ℝ×E→A₂) (A : ι→ℝ×E→A₁) (G : Edge U→ℝ×E→ℝ)
    (hA : ∀i,ContDiffOn ℝ ∞ (A i) (s×ˢU i))
    (hDA : ∀i t,t∈s→∀x∈U i,extDeriv (fun y=>A i (t,y)) x=B (t,x))
    (hG : ∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2)))
    (hDG : ∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
      HasFDerivAt (fun y=>G e (t,y)) (asCovector (A e.1.2 (t,x))-asCovector (A e.1.1 (t,x))) x)
    (hC : ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0) :
    ∃L : ℝ×E→A₁,ContDiffOn ℝ ∞ L (s×ˢV) ∧
      ∀t∈s,∀x∈V,extDeriv (fun y=>L (t,y)) x=B (t,x) := by
  classical
  obtain ⟨a,ha,haDiff⟩:=exists_smooth_potentials_on_closed_carrier s hs K V hK hVK U hU hKU G hG hC
  let P : ι→ℝ×E→A₁ := fun i z=>A i z-(show A₁ from dₓ (a i) z.1 z.2)
  have hUV (i : ι) : IsOpen (V∩U i) := hV.inter (hU i)
  have hP (i : ι) : ContDiffOn ℝ ∞ (P i) (s×ˢ(V∩U i)) :=
    ((hA i).mono (fun _ h=>⟨h.1,h.2.2⟩)).sub (modelSpatialDifferential_smooth (ha i) hsD (hUV i))
  have hEq (i j : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈(V∩U i)∩U j) :
      P i (t,x)=P j (t,x) := by
    let O := (V∩U i)∩U j
    have hO : IsOpen O := (hUV i).inter (hU j)
    have hi : ContDiffOn ℝ ∞ (a i) (s×ˢO) := (ha i).mono (fun _ h=>⟨h.1,h.2.1⟩)
    have hj : ContDiffOn ℝ ∞ (a j) (s×ˢO) := (ha j).mono (fun _ h=>⟨h.1,h.2.1.1,h.2.2⟩)
    have hD := spatialDifferential_of_difference (F := totalizeOverlap U G i j) hO
      ((scalarSmoothOn_model_iff _ _ _).mpr hi) ((scalarSmoothOn_model_iff _ _ _).mpr hj)
      t ht hx (fun y hy=>(haDiff i j t ht y hy).symm)
    have hD' := totalizedOverlap_ModelDifferential A G hDG i j t ht x ⟨hx.1.2,hx.2⟩
    change (show A₁ from dₓ (totalizeOverlap U G i j) t x)=
      (show A₁ from dₓ (a j) t x)-(show A₁ from dₓ (a i) t x) at hD
    rw [hD'] at hD
    exact sub_eq_sub_iff_sub_eq_sub.mpr (by simpa only [neg_sub] using congrArg Neg.neg hD)
  have hPD (i : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈V∩U i) :
      extDeriv (fun y=>P i (t,y)) x=B (t,x) := by
    let DG := fun y=>(show A₁ from dₓ (a i) t y)
    have hAi : DifferentiableAt ℝ (fun y=>A i (t,y)) x :=
      ((hA i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)).differentiableOn (by simp)
        |>.differentiableAt ((hU i).mem_nhds hx.2)
    have hGf : ContDiffOn ℝ ∞ DG (V∩U i) :=
      (modelSpatialDifferential_smooth (ha i) hsD (hUV i)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
    have hGi : DifferentiableAt ℝ DG x :=
      (hGf.differentiableOn (by simp)).differentiableAt ((hUV i).mem_nhds hx)
    have hSub := Chapter07ActualConvexCoverLocalPrimitives.extDerivWithin_sub_one
      (fun y=>A i (t,y)) DG (uniqueDiffWithinAt_univ (𝕜:=ℝ) (x:=x))
      hAi.differentiableWithinAt hGi.differentiableWithinAt
    simp only [extDerivWithin_univ] at hSub
    change extDeriv (fun y=>A i (t,y)-DG y) x=_
    rw [hSub,hDA i t ht x hx.2,modelSpatialDifferential_closed (ha i) (hUV i) t ht x hx,sub_zero]
  have hcover : V⊆⋃i,U i := hVK.trans hKU
  let pick (x : E) (hx : x∈V) := (mem_iUnion.mp (hcover hx)).choose
  let L := fun z : ℝ×E=>if hz : z.2∈V then P (pick z.2 hz) z else 0
  have hLocal (i : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈V∩U i) : L (t,x)=P i (t,x) := by
    have e := hx.1
    simp only [L,e,dif_pos]
    have hxP : x∈U (pick x e) := (mem_iUnion.mp (hcover e)).choose_spec
    exact hEq (pick x e) i t ht x ⟨⟨e,hxP⟩,hx.2⟩
  refine ⟨L,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hz.2)
    let O := V∩U i
    have hzO : z.2∈O := ⟨hz.2,hi⟩
    have hPs : ContDiffOn ℝ ∞ L (s×ˢO) :=
      (hP i).congr (fun w hw=>hLocal i w.1 hw.1 w.2 hw.2)
    have hN : s×ˢO∈𝓝[s×ˢV] z := by
      have hProd : univ×ˢO∈𝓝 z := prod_mem_nhds (by simp) ((hUV i).mem_nhds hzO)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hProd] with w hw hwo
      exact ⟨hw.1,hwo.2⟩
    exact (hPs z ⟨hz.1,hzO⟩).mono_of_mem_nhdsWithin hN
  · intro t ht x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hx)
    have hGerm : (fun y=>L (t,y)) =ᶠ[𝓝 x] (fun y=>P i (t,y)) := by
      filter_upwards [(hUV i).mem_nhds ⟨hx,hi⟩] with y hy
      exact hLocal i t ht y hy
    rw [hGerm.extDeriv_eq]
    exact hPD i t ht x ⟨hx,hi⟩

#print axioms totalizedOverlap_ModelDifferential
#print axioms exists_smooth_ambient_primitive_from_corrected_overlap
end CannasHarness.Chapter07ActualAmbientOneFormDescent

