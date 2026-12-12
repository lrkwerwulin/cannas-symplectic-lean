import CannasHarness.Chapter07ActualManifoldOverlapCoboundary

/-! Spatial differentiation of a genuine jointly smooth scalar family
on an actual manifold patch. The parameter is not differentiated here,
and no smooth extension outside its indicated closed interval is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualManifoldScalarDifferential
open Ch07ActualManifoldOverlapCoboundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "L₁" => (E→L[ℝ]ℝ)

/-- Degree-one native alternating tensor written in its true covector form. -/
def asOne : L₁ →L[ℝ] A₁ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

theorem asOne_eval (L : L₁) (v : Fin 1→E) : asOne L v=L (v 0) := rfl

def spatialDifferential (F : ℝ×M→ℝ) (t : ℝ) : Form E M 1 :=
  fun x => show A₁ from asOne (E:=E) (show L₁ from mfderiv IE IR (fun y=>F (t,y)) x)

theorem scalar_slice_chart_smooth {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (t : ℝ) (ht : t∈s) (p : M) :
    ContDiffOn ℝ ∞ (fun y=>scalarInChart (E := E) F p (t,y))
      (chartPatch (E := E) U p) :=
  (hF p).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem scalar_slice_contMDiffAt {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (hU : IsOpen U)
    (t : ℝ) (ht : t∈s) (p : M) (hp : p∈U) :
    ContMDiffAt IE IR ∞ (fun x=>F (t,x)) p := by
  let e := chartAt E p
  let f := fun y=>scalarInChart (E := E) F p (t,y)
  have hAt : ContDiffAt ℝ ∞ f (e p) :=
    (scalar_slice_chart_smooth hF t ht p).contDiffAt
      ((chartPatch_open hU p).mem_nhds (chartPatch_self hp))
  have he : ContMDiffAt IE IE ∞ e p :=
    (contMDiffOn_chart (I := IE) (n := ∞) p (mem_chart_source E p)).contMDiffAt
    (e.open_source.mem_nhds (mem_chart_source E p))
  have hC : ContMDiffAt IE IR ∞ (f ∘ e) p := hAt.contMDiffAt.comp p he
  apply hC.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E p)] with x hx
  change F (t,x)=F (t,e.symm (e x))
  rw [e.left_inv hx]

/-- The chart tensor of the literal manifold spatial derivative is the
degree-one alternating form of the actual derivative of its scalar chart. -/
theorem spatialDifferential_inChart {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (hU : IsOpen U)
    (t : ℝ) (ht : t∈s) (p : M) {y : E} (hy : y∈chartPatch (E := E) U p) :
    (spatialDifferential (E := E) F t).inChart p y =
      asOne (fderiv ℝ (fun z=>scalarInChart (E := E) F p (t,z)) y) := by
  let e := chartAt E p
  let f : M→ℝ := fun x=>F (t,x)
  have hFAt := (scalar_slice_contMDiffAt hF hU t ht (e.symm y) hy.2).mdifferentiableAt
    (by simp)
  have he := (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy.1
  have hD := mfderiv_comp y hFAt he
  rw [mfderiv_eq_fderiv] at hD
  apply ContinuousAlternatingMap.ext
  intro v
  change asOne (E:=E) (mfderiv IE IR f (e.symm y))
      (fun i=>mfderiv IE IE e.symm y (v i)) = asOne (fderiv ℝ (f ∘ e.symm) y) v
  simp only [asOne_eval]
  rw [hD]
  rfl

/-- Joint smoothness of the literal spatial differential, including both
endpoints of a nontrivial closed time interval. This uses true within
differentiation in the product, with fixed restriction to spatial vectors. -/
theorem spatialDifferential_familySmooth {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) :
    FormFamilySmoothOn (spatialDifferential (E := E) F) s U := by
  intro p
  let V := chartPatch (E := E) U p
  let D := s×ˢV
  let g := scalarInChart (E := E) F p
  let J := ContinuousLinearMap.inr ℝ ℝ E
  let P : ((ℝ×E)→L[ℝ]ℝ) →L[ℝ] A₁ :=
    asOne.comp ((ContinuousLinearMap.compL ℝ E (ℝ×E) ℝ).flip J)
  have hV : IsOpen V := chartPatch_open hU p
  have hD : UniqueDiffOn ℝ D := hs.prod hV.uniqueDiffOn
  have hg : ContDiffOn ℝ ∞ g D := hF p
  have hDg : ContDiffOn ℝ ∞ (fderivWithin ℝ g D) D :=
    hg.fderivWithin hD (by rw [ENat.coe_top_add_one])
  have hh := P.contDiff.comp_contDiffOn hDg
  apply hh.congr
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  have hj : HasFDerivAt (fun x : E=>(t,x)) J y := hasFDerivAt_prodMk_right t y
  have hz := ((hg (t,y) ⟨ht,hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp y
    hj.hasFDerivWithinAt (show MapsTo (fun x : E=>(t,x)) V D from fun _ hx=>⟨ht,hx⟩)
  have hx := (hz.hasFDerivAt (hV.mem_nhds hy)).fderiv
  change (spatialDifferential (E := E) F t).inChart p y = P (fderivWithin ℝ g D (t,y))
  rw [spatialDifferential_inChart hF hU t ht p hy]
  change asOne (fderiv ℝ (g ∘ Prod.mk t) y)=asOne ((fderivWithin ℝ g D (t,y)).comp J)
  exact congrArg (asOne (E:=E)) hx

/-- Exterior differentiation of the actual spatial differential is zero,
locally in every chart; no global smoothness off the patch is used. -/
theorem spatialDifferential_extDerivWithin_zero {F : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U) (hU : IsOpen U)
    (t : ℝ) (ht : t∈s) (p : M) {y : E} (hy : y∈chartPatch (E := E) U p) :
    extDerivWithin ((spatialDifferential (E := E) F t).inChart p) (chartAt E p).target y=0 := by
  let f := fun z=>scalarInChart (E := E) F p (t,z)
  let C : ℝ→L[ℝ] (E [⋀^Fin 0]→L[ℝ]ℝ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toLinearIsometry.toContinuousLinearMap
  let h := C ∘ f
  have hf : ContDiffAt ℝ ∞ f y :=
    (scalar_slice_chart_smooth hF t ht p).contDiffAt ((chartPatch_open hU p).mem_nhds hy)
  have hS : ContDiffAt ℝ ∞ h y := C.contDiff.contDiffAt.comp y hf
  have hEq : (spatialDifferential (E := E) F t).inChart p =ᶠ[𝓝 y] extDeriv h := by
    filter_upwards [(chartPatch_open hU p).mem_nhds hy] with w hw
    rw [spatialDifferential_inChart hF hU t ht p hw]
    exact (extDeriv_constOfIsEmpty (𝕜:=ℝ) f w).symm
  rw [hEq.extDerivWithin_eq_nhds]
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy.1)]
  exact extDeriv_extDeriv_apply hS (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)

/-- Differentiate a genuine equality of local scalar families only in
the spatial variable, giving the actual covector difference on the overlap. -/
theorem spatialDifferential_of_difference {s : Set ℝ} {U : Set M}
    (hU : IsOpen U) {F G H : ℝ×M→ℝ}
    (hG : ScalarSmoothOn (E := E) G s U) (hH : ScalarSmoothOn (E := E) H s U)
    (t : ℝ) (ht : t∈s) {x : M} (hx : x∈U)
    (hEq : ∀y∈U,F (t,y)=H (t,y)-G (t,y)) :
    spatialDifferential (E := E) F t x =
      spatialDifferential (E := E) H t x-spatialDifferential (E := E) G t x := by
  have he : (fun y=>F (t,y)) =ᶠ[𝓝 x] (fun y=>H (t,y)-G (t,y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEq y hy
  have hD := he.mfderiv_eq (I := IE) (I' := IR)
  have hHd := (scalar_slice_contMDiffAt hH hU t ht x hx).mdifferentiableAt (by simp)
  have hGd := (scalar_slice_contMDiffAt hG hU t ht x hx).mdifferentiableAt (by simp)
  change asOne (E:=E) (mfderiv IE IR (fun y=>F (t,y)) x)=
    asOne (E:=E) (mfderiv IE IR (fun y=>H (t,y)) x)-asOne (E:=E) (mfderiv IE IR (fun y=>G (t,y)) x)
  rw [hD]
  change asOne (E:=E) (mfderiv IE IR ((fun y=>H (t,y))-(fun y=>G (t,y))) x)=_
  rw [mfderiv_sub hHd hGd]
  exact (asOne (E:=E)).map_sub
    (show L₁ from mfderiv IE IR (fun y=>H (t,y)) x)
    (show L₁ from mfderiv IE IR (fun y=>G (t,y)) x)

#print axioms spatialDifferential_inChart
#print axioms spatialDifferential_familySmooth
#print axioms spatialDifferential_extDerivWithin_zero
#print axioms spatialDifferential_of_difference
end CannasHarness.Smooth.Ch07ActualManifoldScalarDifferential

