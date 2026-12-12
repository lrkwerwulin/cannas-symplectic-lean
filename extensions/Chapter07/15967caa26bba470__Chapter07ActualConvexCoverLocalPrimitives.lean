import CannasHarness.Chapter07ActualParametricScalarPrimitive

/-! Construct all actual local primitives and scalar overlap potentials
on a family of closed convex coordinate neighborhoods. The genuine open
cover consists of their interiors. A disjoint pair supplies no input and
never needs a normalized potential. No smooth choice was assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Chapter07ActualConvexCoverLocalPrimitives
open Chapter07ActualParametricTwoFormPrimitive Chapter07ActualParametricScalarPrimitive
variable {E : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

theorem extDerivWithin_of_restriction {k : ℕ}
    (A : E→E [⋀^Fin k]→L[ℝ]ℝ) {D W : Set E} {x : E}
    (hDW : D⊆W) (hD : UniqueDiffWithinAt ℝ D x) (hA : DifferentiableWithinAt ℝ A W x) :
    extDerivWithin A D x=extDerivWithin A W x := by
  unfold extDerivWithin
  rw [(hA.hasFDerivWithinAt.mono hDW).fderivWithin hD]

theorem extDerivWithin_sub_one (A B : E→A₁) {D : Set E} {x : E}
    (hD : UniqueDiffWithinAt ℝ D x)
    (hA : DifferentiableWithinAt ℝ A D x) (hB : DifferentiableWithinAt ℝ B D x) :
    extDerivWithin (fun y=>A y-B y) D x=extDerivWithin A D x-extDerivWithin B D x := by
  unfold extDerivWithin
  rw [fderivWithin_fun_sub hD hA hB]
  exact map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _

/-- No local primitives or overlap potentials are given. Produce
both families, with the literal differential, on the actual convex-cover
interiors and every original t in s. The chosen centers are spatial and
constant in the parameter. -/
theorem exists_parametric_local_primitive_overlap_data
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (D : ι→Set E) (hD : ∀i,IsClosed (D i)) (hCv : ∀i,Convex ℝ (D i))
    (hInt : ∀i,(interior (D i)).Nonempty)
    (B : ℝ×E→A₂) (hB : ∀i,ContDiffOn ℝ ∞ B (s×ˢD i))
    (hBC : ∀i t,t∈s→∀x∈D i,extDerivWithin (fun y=>B (t,y)) (D i) x=0) :
    let U := fun i=>interior (D i)
    ∃ (A : ι→ℝ×E→A₁) (F : ι→ι→ℝ×E→ℝ),
      (∀i,ContDiffOn ℝ ∞ (A i) (s×ˢD i)) ∧
      (∀i t,t∈s→∀x∈D i,extDerivWithin (fun y=>A i (t,y)) (D i) x=B (t,x)) ∧
      (∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j))) ∧
      ∀i j t,t∈s→∀x∈U i∩U j,
        HasFDerivAt (fun y=>F i j (t,y)) (asCovector (A j (t,x))-asCovector (A i (t,x))) x := by
  dsimp only
  let U := fun i=>interior (D i)
  let c : ι→E := fun i=>(hInt i).choose
  let A : ι→ℝ×E→A₁ := fun i=>parametricRadialOneForm B (c i)
  have hA (i : ι) := parametric_radial_oneform_smooth_exact B s hs hCs hIs (D i) (hD i)
    (hCv i) (hInt i) (c i) (interior_subset (hInt i).choose_spec) (hB i) (hBC i)
  have hF (i j : ι) :
      ∃F : ℝ×E→ℝ,ContDiffOn ℝ ∞ F (s×ˢ(U i∩U j)) ∧
        ∀t∈s,∀x∈U i∩U j,
          HasFDerivAt (fun y=>F (t,y)) (asCovector (A j (t,x))-asCovector (A i (t,x))) x := by
    by_cases hN : (U i∩U j).Nonempty
    · let V := D i∩D j
      have hV : IsClosed V := (hD i).inter (hD j)
      have hVC : Convex ℝ V := (hCv i).inter (hCv j)
      obtain ⟨p,hp⟩:=hN
      have hVI : (interior V).Nonempty := ⟨p,by rwa [show V=D i∩D j from rfl,interior_inter]⟩
      have hVp : p∈V := ⟨interior_subset hp.1,interior_subset hp.2⟩
      have hUsub : U i∩U j⊆V := inter_subset_inter interior_subset interior_subset
      have hUD := uniqueDiffOn_convex hVC hVI
      let a : ℝ×E→A₁ := fun q=>A j q-A i q
      have ha : ContDiffOn ℝ ∞ a (s×ˢV) :=
        ((hA j).1.mono (fun _ hz=>⟨hz.1,hz.2.2⟩)).sub
          ((hA i).1.mono (fun _ hz=>⟨hz.1,hz.2.1⟩))
      have haC (t : ℝ) (ht : t∈s) (x : E) (hx : x∈V) :
          extDerivWithin (fun y=>a (t,y)) V x=0 := by
        have hd (k : ι) : DifferentiableOn ℝ (fun y=>A k (t,y)) (D k) :=
          ((hA k).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            (fun _ hy=>⟨ht,hy⟩)).differentiableOn (by simp)
        have hJ := hd j x hx.2
        have hI := hd i x hx.1
        change extDerivWithin (fun y=>A j (t,y)-A i (t,y)) V x=0
        rw [extDerivWithin_sub_one _ _ (hUD x hx) (hJ.mono inter_subset_right) (hI.mono inter_subset_left),
          extDerivWithin_of_restriction _ inter_subset_right (hUD x hx) hJ,
          extDerivWithin_of_restriction _ inter_subset_left (hUD x hx) hI,
          (hA j).2 t ht x hx.2,(hA i).2 t ht x hx.1,sub_self]
      have hP := parametric_closed_oneform_has_smooth_scalar_primitive
        a s hs hCs hIs V hV hVC hVI p hVp ha haC
      let F := parametricRadialScalar (fun q=>asCovector (a q)) p
      refine ⟨F,hP.1.mono (fun _ h=>⟨h.1,hUsub h.2⟩),?_⟩
      intro t ht x hx
      have hNx : V ∈ 𝓝 x := mem_of_superset ((isOpen_interior.inter isOpen_interior).mem_nhds hx) hUsub
      have h := (hP.2 t ht x (hUsub hx)).hasFDerivAt hNx
      simpa only [F,a,map_sub] using h
    · refine ⟨fun _=>0,contDiffOn_const,?_⟩
      intro t _ht x hx
      exact False.elim (hN ⟨x,hx⟩)
  choose F hFs hFd using hF
  exact ⟨A,F,fun i=>(hA i).1,fun i=>(hA i).2,hFs,hFd⟩

/-- The local data also follow from one actual closed family on the
surrounding open set; no within-closedness premise on the auxiliary
closed balls is introduced. -/
theorem exists_local_primitive_overlap_data_from_open
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (W : Set E) (hW : IsOpen W) (D : ι→Set E) (hD : ∀i,IsClosed (D i))
    (hCv : ∀i,Convex ℝ (D i)) (hInt : ∀i,(interior (D i)).Nonempty)
    (hDW : ∀i,D i⊆W) (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (s×ˢW))
    (hClosed : ∀t∈s,∀x∈W,extDeriv (fun y=>B (t,y)) x=0) :
    let U := fun i=>interior (D i)
    ∃ (A : ι→ℝ×E→A₁) (F : ι→ι→ℝ×E→ℝ),
      (∀i,ContDiffOn ℝ ∞ (A i) (s×ˢD i)) ∧
      (∀i t,t∈s→∀x∈D i,extDerivWithin (fun y=>A i (t,y)) (D i) x=B (t,x)) ∧
      (∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j))) ∧
      ∀i j t,t∈s→∀x∈U i∩U j,
        HasFDerivAt (fun y=>F i j (t,y)) (asCovector (A j (t,x))-asCovector (A i (t,x))) x := by
  apply exists_parametric_local_primitive_overlap_data s hs hCs hIs D hD hCv hInt B
    (fun i=>hB.mono (fun _ hz=>⟨hz.1,hDW i hz.2⟩))
  intro i t ht x hx
  have hBw : ContDiffOn ℝ ∞ (fun y=>B (t,y)) W :=
    hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
  have hd := (hBw x (hDW i hx)).differentiableWithinAt (by simp)
  rw [extDerivWithin_of_restriction _ (hDW i) (uniqueDiffOn_convex (hCv i) (hInt i) x hx) hd]
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds (hW.mem_nhds (hDW i hx))]
  exact hClosed t ht x (hDW i hx)

#print axioms extDerivWithin_of_restriction
#print axioms exists_parametric_local_primitive_overlap_data
#print axioms exists_local_primitive_overlap_data_from_open
end CannasHarness.Chapter07ActualConvexCoverLocalPrimitives

