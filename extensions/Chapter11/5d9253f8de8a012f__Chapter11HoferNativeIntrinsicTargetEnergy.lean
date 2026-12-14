import CannasHarness.Chapter11HoferNativeAmbientScalarExterior
import CannasHarness.Chapter11HoferNativeCylindricalAlmostComplex

/-! The first-order density is exactly the pullback of the exterior
derivative of the smooth cutoff form on the *actual* symplectization.
This interprets Hofer energy for C¹ maps without taking a classical
source derivative of their only continuous pulled-back one-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19800000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "F" => ℝ×E
local notation "N" => ℝ×M
local notation "IC" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,P)

/-- The exact product atlas, stated explicitly on the underlying
norm-product model used by the existing native form type. -/
scoped instance (priority := low) nativeHoferSymplectizationProductAtlas : ChartedSpace F N :=
  show ChartedSpace (ModelProd ℝ E) N from prodChartedSpace ℝ ℝ E M

local instance : IsManifold IC ∞ N := by
  rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IR) (I':=IE) (n:=∞) ℝ M

def nativeSymplectizationHoferCutoffForm (α : Form E M 1) (c : AdmissibleHoferCutoff) :
    Form F N 1 := fun p=>c.toFun p.1 • Form.pullback (E:=F) (Prod.snd : N→M) α p

def nativeSymplectizationHoferDensity (α : Form E M 1) (u : P→M) (a : P→ℝ)
    (c : AdmissibleHoferCutoff) (z : P) : ℝ :=
  Form.eval₂ (Form.pullback (E:=P) (fun y=>(a y,u y))
    (Form.exteriorDerivative (nativeSymplectizationHoferCutoffForm α c))) z domainS domainT

def nativeSymplectizationHoferEnergy (α : Form E M 1) (u : P→M) (a : P→ℝ) (U : Set P) : ℝ≥0∞ :=
  ⨆ c : AdmissibleHoferCutoff,∫⁻ z in U,ENNReal.ofReal (nativeSymplectizationHoferDensity α u a c z) ∂volume

variable [FiniteDimensional ℝ E]

private theorem native_contact_projection_pullback_smooth (α : Form E M 1) (hα : α.IsSmooth) :
    (Form.pullback (E:=F) (Prod.snd : N→M) α).IsSmooth := by
  intro p
  let e := chartAt F p
  let π₀ : N→M := Prod.snd
  let g : F→M := π₀∘e.symm
  have hπ : ContMDiff IC IE ∞ π₀ := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hChart : ContMDiffOn IC IC ∞ (e.symm : F→N) e.target := contMDiffOn_chart_symm
  have hg : ContMDiffOn IC IE ∞ g e.target := hπ.comp_contMDiffOn hChart
  have h (y : F) (hy : y∈e.target) :
      Form.inChart (Form.pullback (E:=F) π₀ α) p y=Form.pullback (E:=F) g α y := by
    have he := ((hChart y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hDer := mfderiv_comp y (hπ.mdifferentiableAt (by simp)) he
    apply ContinuousAlternatingMap.ext
    intro w
    change α (g y) (fun i=>mfderiv IC IE π₀ (e.symm y) (mfderiv IC IC e.symm y (w i)))=
      α (g y) (fun i=>mfderiv IC IE g y (w i))
    rw [hDer]; rfl
  intro y hy
  exact ((actual_local_pullback_contDiffAt α hα g e.open_target hg y hy).contDiffWithinAt).congr
    (fun q hq=>h q hq) (h y hy)

theorem native_symplectization_hofer_cutoff_form_smooth
    (α : Form E M 1) (hα : α.IsSmooth) (c : AdmissibleHoferCutoff) :
    (nativeSymplectizationHoferCutoffForm α c).IsSmooth := by
  intro p
  let e := chartAt F p
  let B := Form.pullback (E:=F) (Prod.snd : N→M) α
  have hChart : ContMDiffOn IC IC ∞ (e.symm : F→N) e.target := contMDiffOn_chart_symm
  have hProj : ContMDiff IC IR ∞ (Prod.fst : N→ℝ) := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hc : ContMDiff IC IR ∞ (fun q : N=>c.toFun q.1) :=
    c.smooth.contMDiff.comp hProj
  have ht : ContDiffOn ℝ ∞ (fun y=>c.toFun (e.symm y).1) e.target :=
    (hc.comp_contMDiffOn hChart).contDiffOn
  have hEq : Form.inChart (nativeSymplectizationHoferCutoffForm α c) p =
      fun y=>c.toFun (e.symm y).1 • Form.inChart B p y := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [hEq]
  exact ht.smul (native_contact_projection_pullback_smooth α hα p)

theorem native_symplectization_hofer_cutoff_exterior_eval
    (α : Form E M 1) (hα : α.IsSmooth) (c : AdmissibleHoferCutoff) (p : N) (s t : F) :
    Form.eval₂ (Form.exteriorDerivative (nativeSymplectizationHoferCutoffForm α c)) p s t =
      deriv c.toFun p.1*(s.1*Form.eval₁ α p.2 t.2-t.1*Form.eval₁ α p.2 s.2)+
        c.toFun p.1*Form.eval₂ (Form.exteriorDerivative α) p.2 s.2 t.2 := by
  let B := Form.pullback (E:=F) (Prod.snd : N→M) α
  let f : N→ℝ := c.toFun∘Prod.fst
  have hc : ContMDiff IR IR ∞ c.toFun := c.smooth.contMDiff
  have hπ : ContMDiff IC IE ∞ (Prod.snd : N→M) := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hProj : ContMDiff IC IR ∞ (Prod.fst : N→ℝ) := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hSnd : mfderiv IC IE (Prod.snd : N→M) p=ContinuousLinearMap.snd ℝ ℝ E := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hFst : mfderiv IC IR (Prod.fst : N→ℝ) p=ContinuousLinearMap.fst ℝ ℝ E := by
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hD₁ (w : F) : mfderiv IC IR f p w=deriv c.toFun p.1*w.1 := by
    unfold f
    rw [mfderiv_comp p (hc.mdifferentiableAt (by simp)) (hProj.mdifferentiableAt (by simp)),
      hFst,mfderiv_eq_fderiv]
    change fderiv ℝ c.toFun p.1 w.1=deriv c.toFun p.1*w.1
    rw [fderiv_eq_deriv_mul]
  have hB₁ (w : F) : Form.eval₁ B p w=Form.eval₁ α p.2 w.2 := by
    change α p.2 (fun i=>mfderiv IC IE (Prod.snd : N→M) p (![w] i))=α p.2 ![w.2]
    rw [hSnd]
    apply congrArg
    funext i
    fin_cases i
    rfl
  have hB₂ : Form.eval₂ (Form.exteriorDerivative B) p s t=
      Form.eval₂ (Form.exteriorDerivative α) p.2 s.2 t.2 := by
    change Form.exteriorDerivative (Form.pullback (E:=F) (Prod.snd : N→M) α) p ![s,t]=
      Form.exteriorDerivative α p.2 ![s.2,t.2]
    rw [exteriorDerivative_pullback_onOpen Prod.snd isOpen_univ hπ.contMDiffOn α hα p (mem_univ p),
      hSnd]
    change (Form.exteriorDerivative α p.2) (fun i=>(![s,t] i).2)=
      (Form.exteriorDerivative α p.2) ![s.2,t.2]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  change Form.eval₂ (Form.exteriorDerivative (fun q=>f q • B q)) p s t=_
  rw [native_manifold_scalar_one_form_exterior_eval f (hc.comp hProj) B
    (native_contact_projection_pullback_smooth α hα) p s t,hD₁,hD₁,hB₁,hB₁,hB₂]
  change _ + c.toFun p.1 * _ = _
  ring

theorem native_symplectization_hofer_density_is_actual_first_jet
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    (c : AdmissibleHoferCutoff) (z : P)
    (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z) :
    nativeSymplectizationHoferDensity α u a c z=nativeBubbleCutoffJet α u a c z := by
  let D := mfderiv IP IC (fun y=>(a y,u y)) z
  let A := Form.exteriorDerivative (nativeSymplectizationHoferCutoffForm α c)
  have hd : nativeSymplectizationHoferDensity α u a c z =
      Form.eval₂ A (a z,u z) (D domainS) (D domainT) := by
    change A (a z,u z) (fun i=>D (![domainS,domainT] i))= A (a z,u z) ![D domainS,D domainT]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  have hD (w : P) : D w=(fderiv ℝ a z w,mfderiv IP IE u z w) := by
    unfold D
    rw [show IC=ModelWithCorners.prod IR IE from modelWithCornersSelf_prod]
    exact native_symplectization_product_actual_derivative u a z w hu ha
  rw [hd,native_symplectization_hofer_cutoff_exterior_eval α hα c,hD,hD]
  simp only [nativeBubbleCutoffJet]

theorem native_symplectization_hofer_energy_eq_first_order_of_C1
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ) (U : Set P)
    (hu : ContMDiff IP IE 1 u) (ha : ContDiff ℝ 1 a) :
    nativeSymplectizationHoferEnergy α u a U=nativeFirstOrderHoferEnergy α u a U := by
  unfold nativeSymplectizationHoferEnergy nativeFirstOrderHoferEnergy
  apply iSup_congr
  intro c
  apply lintegral_congr
  intro z
  exact congrArg ENNReal.ofReal (native_symplectization_hofer_density_is_actual_first_jet α hα u a c z
    ((hu z).mdifferentiableAt (by simp)) (ha.differentiable (by simp) z))

#print axioms native_symplectization_hofer_cutoff_form_smooth
#print axioms native_symplectization_hofer_cutoff_exterior_eval
#print axioms native_symplectization_hofer_density_is_actual_first_jet
#print axioms native_symplectization_hofer_energy_eq_first_order_of_C1
end CannasHarness.Smooth.Ch11HoferNativeBubble
