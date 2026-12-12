import CannasHarness.Chapter07ActualManifoldScalarDifferential
import CannasHarness.CodexAIGCSelectedStatements

/-! Actual global differential-form descent from local one-form
primitives and a corrected scalar additive overlap cocycle. The output
is the original native Form.IsSmoothFamily and Form.IsExteriorDerivative,
not a new abstract gluing assertion or a chosen global primitive. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualNativeOneFormDescent
open Ch07ActualManifoldOverlapCoboundary Ch07ActualManifoldScalarDifferential
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)

theorem inChart_sub {k : ℕ} (A B : Form E M k) (p : M) :
    (A-B).inChart p=fun y=>A.inChart p y-B.inChart p y := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Equality on the actual manifold patch induces equality of chart
coefficients on its true chart domain. No differentiability is needed. -/
theorem inChart_eq_of_patch_eq {k : ℕ} {U : Set M} {A B : Form E M k}
    (h : ∀x∈U,A x=B x) (p : M) {y : E} (hy : y∈chartPatch (E := E) U p) :
    A.inChart p y=B.inChart p y := by
  unfold Form.inChart Form.pullback
  rw [h _ hy.2]

theorem familySmoothOn_mono {k : ℕ} {A : ℝ→Form E M k} {s : Set ℝ} {U V : Set M}
    (hA : FormFamilySmoothOn A s U) (hVU : V⊆U) :
    FormFamilySmoothOn A s V :=
  fun p=>(hA p).mono fun _ hz=>⟨hz.1,hz.2.1,hVU hz.2.2⟩

theorem scalarSmoothOn_mono {F : ℝ×M→ℝ} {s : Set ℝ} {U V : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (hVU : V⊆U) :
    ScalarSmoothOn (E := E) F s V :=
  fun p=>(hF p).mono fun _ hz=>⟨hz.1,hz.2.1,hVU hz.2.2⟩

theorem form_slice_chart_contDiffAt {k : ℕ} {A : ℝ→Form E M k} {s : Set ℝ} {U : Set M}
    (hA : FormFamilySmoothOn A s U) (hU : IsOpen U) (t : ℝ) (ht : t∈s)
    (p : M) {y : E} (hy : y∈chartPatch (E := E) U p) :
    ContDiffAt ℝ ∞ ((A t).inChart p) y :=
  ((hA p).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hy'=>⟨ht,hy'⟩)).contDiffAt ((chartPatch_open hU p).mem_nhds hy)

theorem extDerivWithin_sub_one {A B : E→A₁} {D : Set E} {x : E}
    (hD : UniqueDiffWithinAt ℝ D x)
    (hA : DifferentiableWithinAt ℝ A D x) (hB : DifferentiableWithinAt ℝ B D x) :
    extDerivWithin (fun y=>A y-B y) D x = extDerivWithin A D x-extDerivWithin B D x := by
  unfold extDerivWithin
  rw [fderivWithin_fun_sub hD hA hB]
  exact map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _

/-- The actual locally adjusted forms preserve the original exact
differential; the correction is the derivative of a real scalar. -/
theorem adjusted_local_exact {A : ℝ→Form E M 1} {B : ℝ→Form E M 2}
    {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M} [IsManifold 𝓘(ℝ,E) ∞ M]
    (hA : FormFamilySmoothOn A s U) (hF : ScalarSmoothOn (E := E) F s U)
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (t : ℝ) (ht : t∈s)
    (p : M) {y : E} (hy : y∈chartPatch (E := E) U p)
    (hDA : (B t).inChart p y=extDerivWithin ((A t).inChart p) (chartAt E p).target y) :
    (B t).inChart p y = extDerivWithin
      ((A t-spatialDifferential (E := E) F t).inChart p) (chartAt E p).target y := by
  have hG := spatialDifferential_familySmooth hF hs hU
  have hAd := (form_slice_chart_contDiffAt hA hU t ht p hy).differentiableAt (by simp)
  have hGd := (form_slice_chart_contDiffAt hG hU t ht p hy).differentiableAt (by simp)
  rw [inChart_sub,extDerivWithin_sub_one ((chartAt E p).open_target.uniqueDiffOn y hy.1)
    hAd.differentiableWithinAt hGd.differentiableWithinAt,
    spatialDifferential_extDerivWithin_zero hF hU t ht p hy,sub_zero]
  exact hDA

/-- Choose one actual patch containing x using nothing but the cover.
An empty manifold is allowed. -/
def coverIndex (U : ι→Set M) (hCover : (univ : Set M)⊆⋃i,U i) (x : M) : ι :=
  (mem_iUnion.mp (hCover (mem_univ x))).choose

omit [TopologicalSpace M] in
theorem coverIndex_mem (U : ι→Set M) (hCover : (univ : Set M)⊆⋃i,U i) (x : M) :
    x∈U (coverIndex U hCover x) :=
  (mem_iUnion.mp (hCover (mem_univ x))).choose_spec

def gluedOneForm (U : ι→Set M) (hCover : (univ : Set M)⊆⋃i,U i)
    (A : ι→ℝ→Form E M 1) (t : ℝ) : Form E M 1 :=
  fun x=>A (coverIndex U hCover x) t x

theorem gluedOneForm_eq (U : ι→Set M) (hCover : (univ : Set M)⊆⋃i,U i)
    (A : ι→ℝ→Form E M 1) (s : Set ℝ)
    (hEq : ∀i j t,t∈s→∀x∈U i∩U j,A i t x=A j t x)
    (i : ι) (t : ℝ) (ht : t∈s) {x : M} (hx : x∈U i) :
    gluedOneForm U hCover A t x=A i t x :=
  hEq (coverIndex U hCover x) i t ht x ⟨coverIndex_mem U hCover x,hx⟩

/-- True every-chart smoothness of the globally glued one-form, on the
whole original closed parameter interval if s is that interval. -/
theorem gluedOneForm_familySmooth (U : ι→Set M) (hU : ∀i,IsOpen (U i))
    (hCover : (univ : Set M)⊆⋃i,U i) (A : ι→ℝ→Form E M 1) (s : Set ℝ)
    (hEq : ∀i j t,t∈s→∀x∈U i∩U j,A i t x=A j t x)
    (hA : ∀i,FormFamilySmoothOn (A i) s (U i)) :
    Form.IsSmoothFamily (gluedOneForm U hCover A) s := by
  intro p z hz
  let e := chartAt E p
  let i := coverIndex U hCover (e.symm z.2)
  let V := chartPatch (E := E) (U i) p
  have hV : IsOpen V := chartPatch_open (hU i) p
  have hzV : z.2∈V := ⟨hz.2,coverIndex_mem U hCover (e.symm z.2)⟩
  have hLocal : ContDiffOn ℝ ∞ (fun w : ℝ×E=>(gluedOneForm U hCover A w.1).inChart p w.2)
      (s×ˢV) := (hA i p).congr fun w hw=>
        inChart_eq_of_patch_eq (fun _ hx=>gluedOneForm_eq U hCover A s hEq i w.1 hw.1 hx) p hw.2
  have hN : s×ˢV∈𝓝[s×ˢe.target] z := by
    have hProd : univ×ˢV∈𝓝 z := prod_mem_nhds (by simp) (hV.mem_nhds hzV)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hProd] with w hw hwV
    exact ⟨hw.1,hwV.2⟩
  exact (hLocal z ⟨hz.1,hzV⟩).mono_of_mem_nhdsWithin hN

/-- True all-chart exterior derivative equality, not only a formal
pointwise gluing assertion. The argument is local and does not require
differentiability away from the actual patches. -/
theorem gluedOneForm_exact (U : ι→Set M) (hU : ∀i,IsOpen (U i))
    (hCover : (univ : Set M)⊆⋃i,U i) (A : ι→ℝ→Form E M 1) (s : Set ℝ)
    (hEq : ∀i j t,t∈s→∀x∈U i∩U j,A i t x=A j t x)
    (B : ℝ→Form E M 2)
    (hDA : ∀t∈s,∀i p y,y∈chartPatch (E := E) (U i) p→
      (B t).inChart p y=extDerivWithin ((A i t).inChart p) (chartAt E p).target y)
    (t : ℝ) (ht : t∈s) : Form.IsExteriorDerivative (B t) (gluedOneForm U hCover A t) := by
  intro p y hy
  let e := chartAt E p
  let i := coverIndex U hCover (e.symm y)
  let V := chartPatch (E := E) (U i) p
  have hyV : y∈V := ⟨hy,coverIndex_mem U hCover (e.symm y)⟩
  have hSimilar : (gluedOneForm U hCover A t).inChart p =ᶠ[𝓝 y] (A i t).inChart p := by
    filter_upwards [(chartPatch_open (hU i) p).mem_nhds hyV] with w hw
    exact inChart_eq_of_patch_eq (fun _ hx=>gluedOneForm_eq U hCover A s hEq i t ht hx) p
      (show w∈V from hw)
  rw [hSimilar.extDerivWithin_eq_nhds]
  exact hDA t ht i p y hyV

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι]

/-- On an actual finite manifold cover, jointly smooth local primitives
and corrected scalar overlaps produce ONE actual global jointly smooth
primitive. The original native chart exterior derivative is computed.
There is no globally chosen primitive or supplied partition. -/
theorem exists_actual_global_manifold_primitive_of_overlap_cocycle
    (U : ι→Set M) (hU : ∀i,IsOpen (U i)) (hCover : (univ : Set M)⊆⋃i,U i)
    (s : Set ℝ) (hs : UniqueDiffOn ℝ s)
    (B : ℝ→Form E M 2) (A : ι→ℝ→Form E M 1) (F : ι→ι→ℝ×M→ℝ)
    (hA : ∀i,FormFamilySmoothOn (A i) s (U i))
    (hF : ∀i j,ScalarSmoothOn (E := E) (F i j) s (U i∩U j))
    (hDA : ∀t∈s,∀i p y,y∈chartPatch (E := E) (U i) p→
      (B t).inChart p y=extDerivWithin ((A i t).inChart p) (chartAt E p).target y)
    (hDF : ∀i j t,t∈s→∀x∈U i∩U j,spatialDifferential (E := E) (F i j) t x=A j t x-A i t x)
    (hC : ∀i j k t,t∈s→∀x∈U i∩U j∩U k,F i j (t,x)+F j k (t,x)=F i k (t,x)) :
    ∃L : ℝ→Form E M 1,Form.IsSmoothFamily L s ∧
      ∀t∈s,Form.IsExteriorDerivative (B t) (L t) := by
  obtain ⟨h,hh,hCobb⟩ := exists_manifold_smooth_overlap_coboundary (E := E)
    U hU hCover s F hF hC
  let P : ι→ℝ→Form E M 1 := fun i t=>A i t-spatialDifferential (E := E) (h i) t
  have hP (i : ι) : FormFamilySmoothOn (P i) s (U i) := by
    intro p
    exact ((hA i p).sub (spatialDifferential_familySmooth (hh i) hs (hU i) p)).congr
      (fun z _=>congrFun (inChart_sub (A i z.1) (spatialDifferential (E := E) (h i) z.1) p) z.2)
  have hPEq (i j : ι) (t : ℝ) (ht : t∈s) (x : M) (hx : x∈U i∩U j) :
      P i t x=P j t x := by
    have hDiff := spatialDifferential_of_difference (F := F i j) ((hU i).inter (hU j))
      (scalarSmoothOn_mono (hh i) inter_subset_left) (scalarSmoothOn_mono (hh j) inter_subset_right)
      t ht hx (fun y hy=>(hCobb i j t ht y hy).symm)
    have hDF' := hDF i j t ht x hx
    change A i t x-spatialDifferential (E := E) (h i) t x =
      A j t x-spatialDifferential (E := E) (h j) t x
    rw [hDF'] at hDiff
    exact sub_eq_sub_iff_sub_eq_sub.mpr (by simpa only [neg_sub] using congrArg Neg.neg hDiff)
  have hDP (t : ℝ) (ht : t∈s) (i : ι) (p : M) (y : E)
      (hy : y∈chartPatch (E := E) (U i) p) :
      (B t).inChart p y = extDerivWithin ((P i t).inChart p) (chartAt E p).target y :=
    adjusted_local_exact (hA i) (hh i) hs (hU i) t ht p hy (hDA t ht i p y hy)
  exact ⟨gluedOneForm U hCover P,gluedOneForm_familySmooth U hU hCover P s hPEq hP,
    gluedOneForm_exact U hU hCover P s hPEq B hDP⟩

#print axioms adjusted_local_exact
#print axioms gluedOneForm_familySmooth
#print axioms gluedOneForm_exact
#print axioms exists_actual_global_manifold_primitive_of_overlap_cocycle
end CannasHarness.Smooth.Ch07ActualNativeOneFormDescent

