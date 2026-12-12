import CannasHarness.Chapter06CylinderCartanScoped
import CannasHarness.Chapter06TimeDependentPullback

/-! Actual differential-form pullbacks on a true open source; arbitrary
degree. These regularity facts use genuine chart differentials. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06NativeCartan
open Ch16LocalExteriorCalculus Ch06PullbackCalculus Ch06CylinderCalculus
open Ch10GrayNativeAtlasRepair Ch10GrayFlowCoordinateRepair
variable {D E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {k : ℕ}
local notation "IE" => 𝓘(ℝ,E)

/-- Point-local genuine arbitrary-degree pullback differentiability. -/
theorem model_pullback_differentiableAt (f : D → M) {S : Set D} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,D) IE ∞ f S) (A : Form E M k) (hA : A.IsSmooth)
    (x : D) (hx : x∈S) :
    DifferentiableAt ℝ (show D → D [⋀^Fin k]→L[ℝ] ℝ from Form.pullback f A) x := by
  let c := chartAt E (f x)
  let l : D → E := c ∘ f
  let a := Form.inChart A (f x)
  have hcSource : f x ∈ c.source := mem_chart_source E (f x)
  have hcTarget : c (f x) ∈ c.target := c.map_source hcSource
  have hfAt (y : D) (hy : y∈S) := (hf y hy).contMDiffAt (hS.mem_nhds hy)
  have hcAt (q : M) (hq : q∈c.source) : ContMDiffAt IE IE ∞ c q :=
    (contMDiffOn_chart (I := IE) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hciAt (z : E) (hz : z∈c.target) : ContMDiffAt IE IE ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := IE) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hlMAt (y : D) (hy : y∈S) (hfy : f y∈c.source) :
      ContMDiffAt 𝓘(ℝ,D) IE ∞ l y := (hcAt (f y) hfy).comp y (hfAt y hy)
  have hlAt (y : D) (hy : y∈S) (hfy : f y∈c.source) : ContDiffAt ℝ ∞ l y :=
    (hlMAt y hy hfy).contDiffAt
  have hlx := hlAt x hx hcSource
  have hax : ContDiffAt ℝ ∞ a (l x) :=
    (hA (f x) _ hcTarget).contDiffAt (c.open_target.mem_nhds hcTarget)
  have hLx := hlx.fderiv_right (show ∞+1≤(∞ : ℕ∞ω) by simp)
  have hSmooth := ((hax.comp x hlx).differentiableAt (by simp)).continuousAlternatingMapCompContinuousLinearMap
    (hLx.differentiableAt (by simp))
  have hNear : (show D → D [⋀^Fin k]→L[ℝ] ℝ from Form.pullback f A) =ᶠ[𝓝 x]
      (fun y => (a (l y)).compContinuousLinearMap (fderiv ℝ l y)) := by
    have hnS : ∀ᶠ y in 𝓝 x, y∈S := hS.mem_nhds hx
    have hn : ∀ᶠ y in 𝓝 x, y∈S ∧ f y∈c.source :=
      hnS.and ((hfAt x hx).continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hcSource))
    filter_upwards [hn] with y hy
    have hEq : c.symm ∘ l =ᶠ[𝓝 y] f := by
      filter_upwards [(hfAt y hy.1).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy.2)] with z hz
      exact c.left_inv hz
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := IE)
    rw [mfderiv_comp y ((hciAt (l y) (c.map_source hy.2)).mdifferentiableAt (by simp))
      ((hlMAt y hy.1 hy.2).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
    ext vs
    change A (f y) (fun j => mfderiv 𝓘(ℝ,D) IE f y (vs j)) =
      A (c.symm (l y)) (fun j => mfderiv IE IE c.symm (l y) (fderiv ℝ l y (vs j)))
    have hp' : c.symm (l y)=f y := c.left_inv hy.2
    have hv := congrArg (fun L : D →L[ℝ] E => fun j => L (vs j)) hd
    exact (congrArg₂ (fun pt : M => fun ts : Fin k → E => A pt ts) hp' hv).symm
  exact hSmooth.congr_of_eventuallyEq hNear

/-- Degree-independent insertion of an actual tangent field. -/
def insert (V : (x : M) → TangentSpace IE x) (A : Form E M (k+1)) : Form E M k :=
  fun p => (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from A p).curryLeft (show E from V p)

/-- The actual time-zero velocity of a genuine smooth isotopy. -/
def velocity (ρ : Isotopy E M) (p : M) : TangentSpace IE p :=
  (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) IE (fun t : ℝ => ρ.atTime t p) 0) (1 : ℝ)


theorem flowPoint_smoothOn (ρ : Isotopy E M) (p : M) :
    ContMDiffOn 𝓘(ℝ,ℝ×E) IE ∞ (flowPoint ρ p)
      (univ ×ˢ (chartAt E p).target) := by
  intro z hz
  exact (flowPoint_contMDiffAt ρ p hz.2).contMDiffWithinAt

theorem flowPoint_spatial (ρ : Isotopy E M) (p : M) (t : ℝ)
    {y : E} (hy : y∈(chartAt E p).target) (v : E) :
    (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (t,y)) (0,v)=
      (show E →L[ℝ] E from mfderiv IE IE (ρ.atTime t) ((chartAt E p).symm y))
        (chartInverseDerivative p y v) := by
  let j : E → ℝ×E := fun y => (t,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hF := (flowPoint_contMDiffAt ρ p (z := (t,y)) hy).mdifferentiableAt (by simp)
  have H := mfderiv_comp y hF hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at H
  have H' := mfderiv_comp y ((ρ.atTime t).contMDiff.mdifferentiableAt (by simp))
    ((mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy)
  change mfderiv IE IE ((ρ.atTime t) ∘ (chartAt E p).symm) y = _ at H
  rw [H'] at H
  exact (congrArg (fun L : E →L[ℝ] E => L v) H).symm

theorem flowPoint_time (ρ : Isotopy E M) (p : M) (t : ℝ)
    {y : E} (hy : y∈(chartAt E p).target) :
    (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (t,y)) (1,0)=
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) IE
        (fun s : ℝ => ρ.atTime s ((chartAt E p).symm y)) t) 1 := by
  let j : ℝ → ℝ×E := fun s => (s,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) t :=
    hasFDerivAt_prodMk_left t y
  have hF := (flowPoint_contMDiffAt ρ p (z := (t,y)) hy).mdifferentiableAt (by simp)
  have H := mfderiv_comp t hF hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at H
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) H).symm

theorem flowPoint_spatial_zero (ρ : Isotopy E M) (p : M)
    {y : E} (hy : y∈(chartAt E p).target) (v : E) :
    (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y)) (0,v)=
      chartInverseDerivative p y v := by
  rw [flowPoint_spatial ρ p 0 hy]
  have hρ : (ρ.atTime 0 : M → M)=id := funext ρ.starts
  rw [hρ,mfderiv_id]
  rfl

theorem cylinder_vertical_differentiable {A : ℝ×E → (ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ}
    {t : ℝ} {x : E} (hA : DifferentiableAt ℝ A (t,x)) :
    DifferentiableAt ℝ (cylinderVertical A t) x := by
  let C : ((ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
      ((ContinuousLinearMap.apply ℝ ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ×E)).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)
  have hj : DifferentiableAt ℝ (fun y : E => (t,y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact C.differentiableAt.comp x (hA.comp x hj)

/-- Native exterior differentiation at the point whose chart it uses;
no smoothness of A is needed for this definition-level normalization. -/
theorem exterior_at_base (A : Form E M k) (p : M) :
    A.exteriorDerivative p = extDeriv (A.inChart p) (chartAt E p p) := by
  have hChart : mfderiv IE IE (chartAt E p) p=ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self
  unfold Form.exteriorDerivative
  change (extDerivWithin (A.inChart p) (chartAt E p).target (chartAt E p p)).compContinuousLinearMap
    (show E →L[ℝ] E from mfderiv IE IE (chartAt E p) p)=_
  rw [show extDerivWithin (A.inChart p) (chartAt E p).target (chartAt E p p)=
      extDeriv (A.inChart p) (chartAt E p p) by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source (mem_chart_source E p)))],hChart]
  ext vs
  rfl

#print axioms flowPoint_spatial
#print axioms flowPoint_time
#print axioms exterior_at_base


/-- At time zero the cylinder's inserted velocity is exactly the
genuine native contraction in every point of the fixed chart. -/
theorem cylinder_vertical_zero (ρ : Isotopy E M) (A : Form E M (k+1)) (p : M)
    {y : E} (hy : y∈(chartAt E p).target) :
    cylinderVertical (Form.pullback (E := ℝ×E) (F := E) (flowPoint ρ p) A) 0 y=
      (insert (velocity ρ) A).inChart p y := by
  apply ContinuousAlternatingMap.ext
  intro vs
  change (((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from A (flowPoint ρ p (0,y))).compContinuousLinearMap
      (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y))).curryLeft
      ((1,0) : ℝ×E)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E) vs=
    ((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from A ((chartAt E p).symm y)).curryLeft
      (show E from velocity ρ ((chartAt E p).symm y))).compContinuousLinearMap
      (chartInverseDerivative p y) vs
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,Matrix.vecCons,Fin.comp_cons]
  change A (flowPoint ρ p (0,y))
    (Fin.cons ((show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y)) (1,0))
      (fun i => (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y)) (0,vs i)))=
    A ((chartAt E p).symm y)
      (Fin.cons (show E from velocity ρ ((chartAt E p).symm y))
        (fun i => chartInverseDerivative p y (vs i)))
  rw [show flowPoint ρ p (0,y)=(chartAt E p).symm y from ρ.starts _,
    flowPoint_time ρ p 0 hy]
  simp only [flowPoint_spatial_zero ρ p hy]
  rfl

/-- The horizontal part of the actual cylinder pullback at the chart
base is the actual time-dependent tensor pullback. -/
theorem cylinder_horizontal_base (ρ : Isotopy E M) (A : Form E M k) (p : M) (t : ℝ) :
    cylinderHorizontal (Form.pullback (E := ℝ×E) (F := E) (flowPoint ρ p) A) t (chartAt E p p)=
      Form.pullback (E := E) (F := E) (ρ.atTime t) A p := by
  let y := chartAt E p p
  have hy : y∈(chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hY : (chartAt E p).symm y=p := (chartAt E p).left_inv (mem_chart_source E p)
  apply ContinuousAlternatingMap.ext
  intro vs
  change A (ρ.atTime t ((chartAt E p).symm y))
    (fun i => (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (t,y)) (0,vs i))=
    A (ρ.atTime t p) (fun i => (show E →L[ℝ] E from mfderiv IE IE (ρ.atTime t) p) (vs i))
  rw [hY]
  simp only [flowPoint_spatial ρ p t hy]
  rw [hY]
  rw [show chartInverseDerivative p y=ContinuousLinearMap.id ℝ E from chart_inverse_base p]
  rfl

/-- Genuine differentiability of the moving pulled-back coefficient,
with no assumed derivative formula. -/
theorem pullback_time_differentiable (ρ : Isotopy E M) (A : Form E M k)
    (hA : A.IsSmooth) (p : M) :
    DifferentiableAt ℝ (fun t : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime t) A p) 0 := by
  let B : ℝ×E → (ℝ×E) [⋀^Fin k]→L[ℝ] ℝ := Form.pullback (flowPoint ρ p) A
  let y := chartAt E p p
  have hy : y∈(chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hB := model_pullback_differentiableAt (flowPoint ρ p)
    (isOpen_univ.prod (chartAt E p).open_target) (flowPoint_smoothOn ρ p) A hA (0,y) ⟨mem_univ _,hy⟩
  have hj : DifferentiableAt ℝ (fun t : ℝ => (t,y)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const y)
  let C : ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)
  have h := C.differentiableAt.comp 0 (hB.comp 0 hj)
  have he : (fun t : ℝ => C (B (t,y)))=
      (fun t : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime t) A p) := by
    funext t
    exact cylinder_horizontal_base ρ A p t
  change DifferentiableAt ℝ (fun t : ℝ => C (B (t,y))) 0 at h
  rwa [he] at h

#print axioms cylinder_vertical_zero
#print axioms cylinder_horizontal_base
#print axioms pullback_time_differentiable


/-- The inserted exterior derivative is the genuine cylinder exterior
derivative; both tangent types and the source differential are native. -/
theorem cylinder_exterior_zero (ρ : Isotopy E M) (A : Form E M k)
    (hA : A.IsSmooth) (p : M) (vs : Fin k → E) :
    extDeriv (Form.pullback (E := ℝ×E) (F := E) (flowPoint ρ p) A) (0,chartAt E p p)
      (Fin.cons (1,0) (ContinuousLinearMap.inr ℝ ℝ E ∘ vs))=
      insert (velocity ρ) A.exteriorDerivative p vs := by
  let y := chartAt E p p
  have hy : y∈(chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hY : (chartAt E p).symm y=p := (chartAt E p).left_inv (mem_chart_source E p)
  have h := exteriorDerivative_pullback_onOpen (flowPoint ρ p)
    (isOpen_univ.prod (chartAt E p).open_target) (flowPoint_smoothOn ρ p) A hA
    (0,y) ⟨mem_univ _,hy⟩
  rw [exteriorDerivative_model] at h
  rw [h]
  change (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from A.exteriorDerivative (flowPoint ρ p (0,y))).compContinuousLinearMap
    (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y))
    (Fin.cons (1,0) (ContinuousLinearMap.inr ℝ ℝ E ∘ vs))=_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Fin.comp_cons]
  change A.exteriorDerivative (flowPoint ρ p (0,y))
    (Fin.cons ((show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y)) (1,0))
      (fun i => (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE (flowPoint ρ p) (0,y)) (0,vs i)))=
    A.exteriorDerivative p (Fin.cons (show E from velocity ρ p) vs)
  rw [show flowPoint ρ p (0,y)=p from (ρ.starts _).trans hY,
    flowPoint_time ρ p 0 hy]
  simp only [flowPoint_spatial_zero ρ p hy]
  rw [hY,show chartInverseDerivative p y=ContinuousLinearMap.id ℝ E from chart_inverse_base p]
  rfl

/-- Full Cartan magic formula in EVERY positive form degree for the
actual time-zero generating velocity of the given smooth isotopy.
No group law, assumed Cartan equation, or derivative identity is supplied. -/
theorem cartan_positive (ρ : Isotopy E M) (A : Form E M (k+1)) (hA : A.IsSmooth) :
    lieDerivativeByFlow ρ A=
      (insert (velocity ρ) A).exteriorDerivative + insert (velocity ρ) A.exteriorDerivative := by
  funext p
  change (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from lieDerivativeByFlow ρ A p)=
    (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from (insert (velocity ρ) A).exteriorDerivative p)+
    (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from insert (velocity ρ) A.exteriorDerivative p)
  apply ContinuousAlternatingMap.ext
  intro vs
  let y := chartAt E p p
  let B : ℝ×E → (ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ := Form.pullback (flowPoint ρ p) A
  have hy : y∈(chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hB : DifferentiableAt ℝ B (0,y) :=
    model_pullback_differentiableAt (flowPoint ρ p)
      (isOpen_univ.prod (chartAt E p).open_target) (flowPoint_smoothOn ρ p) A hA
      (0,y) ⟨mem_univ _,hy⟩
  have hSplit := cylinder_extDeriv_split B 0 y hB (cylinder_vertical_differentiable hB) vs
  have hTime :
      deriv (fun t : ℝ => cylinderHorizontal B t y vs) 0=(lieDerivativeByFlow ρ A p) vs := by
    have he : (fun t : ℝ => cylinderHorizontal B t y vs)=
        (fun t : ℝ => (Form.pullback (E := E) (F := E) (ρ.atTime t) A p) vs) := by
      funext t
      exact congrArg (fun C : E [⋀^Fin (k+1)]→L[ℝ] ℝ => C vs)
        (cylinder_horizontal_base ρ A p t)
    rw [he]
    exact Ch06TimeDependentPullback.bounded_map_deriv (ContinuousAlternatingMap.apply ℝ E ℝ vs)
      (fun t : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime t) A p) 0
      (pullback_time_differentiable ρ A hA p)
  have hVertical :
      extDeriv (cylinderVertical B 0) y vs=(insert (velocity ρ) A).exteriorDerivative p vs := by
    have hEq : cylinderVertical B 0 =ᶠ[𝓝 y] (insert (velocity ρ) A).inChart p := by
      filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
      exact cylinder_vertical_zero ρ A p hz
    rw [hEq.extDeriv_eq,exterior_at_base]
    rfl
  have hExterior : extDeriv B (0,y) (Fin.cons (1,0) (ContinuousLinearMap.inr ℝ ℝ E ∘ vs))=
      insert (velocity ρ) A.exteriorDerivative p vs := cylinder_exterior_zero ρ A hA p vs
  rw [hTime,hVertical,hExterior] at hSplit
  change (lieDerivativeByFlow ρ A p) vs=
    (insert (velocity ρ) A).exteriorDerivative p vs + insert (velocity ρ) A.exteriorDerivative p vs
  linarith

#print axioms cylinder_exterior_zero
#print axioms cartan_positive


/-- Degree-zero cylinder differential: the only one-form slot is the
genuine time derivative; there is no fictitious degree-minus-one term. -/
theorem cylinder_degree_zero
    (B : ℝ×E → (ℝ×E) [⋀^Fin 0]→L[ℝ] ℝ) (t : ℝ) (x : E)
    (hB : DifferentiableAt ℝ B (t,x)) :
    extDeriv B (t,x) ![(1,0)] =
      deriv (fun s : ℝ => cylinderHorizontal B s x ![]) t := by
  rw [extDeriv_apply hB,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  have he : (Fin.removeNth (0 : Fin 1) (![(1,0)] : Fin 1 → ℝ×E))=
      (![] : Fin 0 → ℝ×E) := Subsingleton.elim _ _
  rw [he]
  have hj : HasDerivAt (fun s : ℝ => (s,x)) ((1,0) : ℝ×E) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hD := (ContinuousAlternatingMap.apply ℝ (ℝ×E) ℝ (![] : Fin 0 → ℝ×E)).differentiableAt.comp
    (t,x) hB
  have ht := hD.hasFDerivAt.comp_hasDerivAt t hj
  have hEq : (fun s : ℝ => B (s,x) (![] : Fin 0 → ℝ×E))=
      (fun s : ℝ => cylinderHorizontal B s x ![]) := by
    funext s
    apply congrArg (B (s,x))
    exact Subsingleton.elim _ _
  change HasDerivAt (fun s : ℝ => B (s,x) (![] : Fin 0 → ℝ×E))
    (fderiv ℝ (fun q : ℝ×E => B q (![] : Fin 0 → ℝ×E)) (t,x) (1,0)) t at ht
  rw [hEq] at ht
  exact ht.deriv.symm

/-- Full Cartan formula in degree zero, where interior insertion of
the function itself is zero and only insertion into its differential remains. -/
theorem cartan_zero (ρ : Isotopy E M) (A : Form E M 0) (hA : A.IsSmooth) :
    lieDerivativeByFlow ρ A=insert (velocity ρ) A.exteriorDerivative := by
  funext p
  change (show E [⋀^Fin 0]→L[ℝ] ℝ from lieDerivativeByFlow ρ A p)=
    (show E [⋀^Fin 0]→L[ℝ] ℝ from insert (velocity ρ) A.exteriorDerivative p)
  apply ContinuousAlternatingMap.ext
  intro vs
  have he : vs=(![] : Fin 0 → E) := Subsingleton.elim _ _
  rw [he]
  let y := chartAt E p p
  let B : ℝ×E → (ℝ×E) [⋀^Fin 0]→L[ℝ] ℝ := Form.pullback (flowPoint ρ p) A
  have hy : y∈(chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hB : DifferentiableAt ℝ B (0,y) :=
    model_pullback_differentiableAt (flowPoint ρ p)
      (isOpen_univ.prod (chartAt E p).open_target) (flowPoint_smoothOn ρ p) A hA
      (0,y) ⟨mem_univ _,hy⟩
  have hTime : deriv (fun t : ℝ => cylinderHorizontal B t y ![]) 0=
      (lieDerivativeByFlow ρ A p) ![] := by
    have heq : (fun t : ℝ => cylinderHorizontal B t y ![])=
        (fun t : ℝ => (Form.pullback (E := E) (F := E) (ρ.atTime t) A p) ![]) := by
      funext t
      exact congrArg (fun C : E [⋀^Fin 0]→L[ℝ] ℝ => C ![])
        (cylinder_horizontal_base ρ A p t)
    rw [heq]
    exact Ch06TimeDependentPullback.bounded_map_deriv (ContinuousAlternatingMap.apply ℝ E ℝ ![])
      (fun t : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime t) A p) 0
      (pullback_time_differentiable ρ A hA p)
  have hExterior := cylinder_exterior_zero ρ A hA p (![] : Fin 0 → E)
  have hEmpty : (Fin.cons ((1,0) : ℝ×E) (ContinuousLinearMap.inr ℝ ℝ E ∘ (![] : Fin 0 → E)))=
      (![(1,0)] : Fin 1 → ℝ×E) := by
    funext i
    fin_cases i
    rfl
  rw [hEmpty] at hExterior
  exact hTime.symm.trans ((cylinder_degree_zero B 0 y hB).symm.trans hExterior)

#print axioms cylinder_degree_zero
#print axioms cartan_zero


/-- Cartan's exercise for an independently named tangent field, once
the given isotopy is genuinely its flow. The premise is only the actual
velocity equation, not a Cartan or pullback-variation identity. -/
theorem cartan_magic_positive (ρ : Isotopy E M)
    (V : (p : M) → TangentSpace IE p)
    (hFlow : SolvesIsotopyOn ρ (fun _ => V) univ)
    (A : Form E M (k+1)) (hA : A.IsSmooth) :
    lieDerivativeByFlow ρ A=(insert V A).exteriorDerivative + insert V A.exteriorDerivative := by
  have hV : velocity ρ=V := by
    funext p
    have h := hFlow 0 (mem_univ 0) p
    rw [ρ.starts p] at h
    exact h
  simpa only [hV] using cartan_positive ρ A hA

/-- The degree-zero case for the same independently named genuine
flow field. The literal formula has only the insertion into dA term. -/
theorem cartan_magic_zero (ρ : Isotopy E M)
    (V : (p : M) → TangentSpace IE p)
    (hFlow : SolvesIsotopyOn ρ (fun _ => V) univ)
    (A : Form E M 0) (hA : A.IsSmooth) :
    lieDerivativeByFlow ρ A=insert V A.exteriorDerivative := by
  have hV : velocity ρ=V := by
    funext p
    have h := hFlow 0 (mem_univ 0) p
    rw [ρ.starts p] at h
    exact h
  simpa only [hV] using cartan_zero ρ A hA

#print axioms cartan_magic_positive
#print axioms cartan_magic_zero


omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A genuine smooth form gives the actual jointly smooth constant
time family, without any extra family-regularity premise. -/
theorem constant_form_family (A : Form E M k) (hA : A.IsSmooth) :
    Form.IsSmoothFamily (fun _ : ℝ => A) univ := by
  intro p
  exact (hA p).comp contDiffOn_snd (fun _ h => h.2)

/-- The exercise's second identity (star), in the author-corrected
current-time convention. It holds for the actual given isotopy and a
constant smooth form in EVERY degree. -/
theorem pullback_time_star (ρ : Isotopy E M) (A : Form E M k) (hA : A.IsSmooth) (t : ℝ) :
    formTimeDerivative (fun s : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime s) A) t=
      Form.pullback (E := E) (F := E) (ρ.atTime t) (lieDerivativeAtTime ρ t A) := by
  funext p
  exact Ch06TimeDependentPullback.partial_lie_time ρ (fun _ : ℝ => A)
    (constant_form_family A hA) p t

#print axioms pullback_time_star

#print axioms model_pullback_differentiableAt
end CannasHarness.Smooth.Ch06NativeCartan
