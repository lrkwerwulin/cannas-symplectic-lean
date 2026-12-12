import CannasHarness.Chapter07ActualConvexCoverLocalPrimitives
import CannasHarness.Chapter07NativeRelativeTimeOverlapDescent

/-! Input only an actual jointly smooth closed two-form family and
pointwise global exactness on the surrounding Euclidean open set.
The local forms, scalar overlap primitives, and exact smooth overlap
cocycle are all constructed on the given convex cover. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Chapter07ActualParametricConvexCoverCech
open Chapter07ActualConvexCoverLocalPrimitives Chapter07ActualParametricScalarPrimitive
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07NativeRelativeTimeOverlapDescent
open Chapter28ActualConvexRadialTwoFormData
variable {E : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- Exact comparison with the earlier native covector differential:
there is no changed sign or normalizing factor. -/
theorem exterior_one_eq_antisym_covector (A : E→A₁) {x : E}
    (hA : DifferentiableAt ℝ A x) (u v : E) :
    extDeriv A x ![u,v] =
      fderiv ℝ (fun y=>asCovector (A y)) x u v-
        fderiv ℝ (fun y=>asCovector (A y)) x v u := by
  have h := (asCovector (E:=E)).hasFDerivAt.comp x hA.hasFDerivAt
  change HasFDerivAt (fun y=>asCovector (A y)) _ x at h
  rw [h.fderiv]
  change alternatizeUncurryFin (fderiv ℝ A x) ![u,v]=_
  rw [actualRadialAlternatize_one_eval]
  simp only [ContinuousLinearMap.comp_apply,asCovector_eval]

variable [Fintype ι]

/-- Actual jointly smooth local primitives and a corrected overlap
cocycle follow from the original analytic family and only pointwise
exactness. This does not assert a global smooth primitive yet. -/
theorem exists_convex_cover_smooth_primitive_cocycle
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (W : Set E) (hW : IsOpen W) (D : ι→Set E) (hD : ∀i,IsClosed (D i))
    (hCv : ∀i,Convex ℝ (D i)) (hInt : ∀i,(interior (D i)).Nonempty) (hDW : ∀i,D i⊆W)
    (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (s×ˢW))
    (hClosed : ∀t∈s,∀x∈W,extDeriv (fun y=>B (t,y)) x=0)
    (hExact : ∀t∈s,∃L : E→A₁,DifferentiableOn ℝ L W ∧
      ∀x∈W,extDeriv L x=B (t,x)) :
    let U := fun i=>interior (D i)
    ∃ (A : ι→ℝ×E→A₁) (G : Edge U→ℝ×E→ℝ),
      (∀i,ContDiffOn ℝ ∞ (A i) (s×ˢD i)) ∧
      (∀i t,t∈s→∀x∈U i,extDeriv (fun y=>A i (t,y)) x=B (t,x)) ∧
      (∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
      (∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
        HasFDerivAt (fun y=>G e (t,y)) (asCovector (A e.1.2 (t,x))-asCovector (A e.1.1 (t,x))) x) ∧
      ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
        G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0 := by
  let U := fun i=>interior (D i)
  obtain ⟨A,F,hA,hDA,hF,hDF⟩ := exists_local_primitive_overlap_data_from_open
    s hs hCs hIs W hW D hD hCv hInt hDW B hB hClosed
  let A' := fun i (p : ℝ×E)=>asCovector (A i p)
  let Ω := fun (t : ℝ) (x u v : E)=>B (t,x) ![u,v]
  have hU (i : ι) : IsOpen (U i) := isOpen_interior
  have hUcv (i : ι) : Convex ℝ (U i) := (hCv i).interior
  have hUW : (⋃i,U i)⊆W := iUnion_subset (fun i=>interior_subset.trans (hDW i))
  have hA' (i : ι) : ContDiffOn ℝ ∞ (A' i) (s×ˢU i) :=
    (asCovector (E:=E)).contDiff.comp_contDiffOn ((hA i).mono (fun _ hz=>⟨hz.1,interior_subset hz.2⟩))
  have hAdiff (i : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈U i) :
      DifferentiableAt ℝ (fun y=>A i (t,y)) x := by
    have hAit : ContDiffOn ℝ ∞ (fun y=>A i (t,y)) (D i) :=
      (hA i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
    exact hAit.differentiableOn (by simp) |>.differentiableAt (mem_interior_iff_mem_nhds.mp hx)
  have hDA' (i : ι) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈U i) :
      extDeriv (fun y=>A i (t,y)) x=B (t,x) := by
    have h := hDA i t ht x (interior_subset hx)
    unfold extDerivWithin at h
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] at h
    exact h
  have hAL (t : ℝ) (ht : t∈s) (i : ι) (x : E) (hx : x∈U i) (u v : E) :
      fderiv ℝ (fun y=>A' i (t,y)) x u v-fderiv ℝ (fun y=>A' i (t,y)) x v u=Ω t x u v := by
    rw [← exterior_one_eq_antisym_covector (fun y=>A i (t,y)) (hAdiff i t ht x hx),hDA' i t ht x hx]
  have hEL (t : ℝ) (ht : t∈s) : ∃L : E→E→L[ℝ]ℝ,
      DifferentiableOn ℝ L (⋃i,U i) ∧∀x∈⋃i,U i,∀u v,
        fderiv ℝ L x u v-fderiv ℝ L x v u=Ω t x u v := by
    obtain ⟨L,hLd,hLe⟩:=hExact t ht
    refine ⟨fun y=>asCovector (L y), (asCovector (E:=E)).differentiable.comp_differentiableOn (hLd.mono hUW),?_⟩
    intro x hx u v
    rw [← exterior_one_eq_antisym_covector L (hLd.differentiableAt (hW.mem_nhds (hUW hx))),
      hLe x (hUW hx)]
  obtain ⟨G,hG,hDG,hGC⟩:=exists_jointly_smooth_overlap_descent U hU hUcv s A' F hA' hF hDF Ω hAL hEL
  exact ⟨A,G,hA,fun i t ht x hx=>hDA' i t ht x hx,hG,hDG,hGC⟩

#print axioms exterior_one_eq_antisym_covector
#print axioms exists_convex_cover_smooth_primitive_cocycle
end CannasHarness.Chapter07ActualParametricConvexCoverCech

