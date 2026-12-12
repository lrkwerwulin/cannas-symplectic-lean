import CannasHarness.Chapter10ActualContactReebFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The original covector's actual kernel and the actual Reeb vector
give a true transverse product. The genuine flow map, with its
computed centre derivative, produces actual smooth inverse charts
on a neighborhood, without an assumed flow box. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
noncomputable section
open Set Filter Topology Function Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualContactReebFlowbox
open Ch10GrayRankOneSolver Ch10GrayNativeContactCoordinates
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

abbrev ReebTransverseKernel (a : Covector E) := LinearMap.ker a.toLinearMap

/-- No metric or supplied transverse basis. The explicit direct-sum
map is u+sr, with exact inverse v ↦ (v−a(v)r,a(v)). -/
def modelReebTransverseEquiv (a : Covector E) (r : E) (hr : a r=1) :
    (ReebTransverseKernel a×ℝ) ≃L[ℝ] E := by
  let K := ReebTransverseKernel a
  let F : (K×ℝ) →L[ℝ] E :=
    K.subtypeL.comp (ContinuousLinearMap.fst ℝ K ℝ)+
      (ContinuousLinearMap.snd ℝ K ℝ).smulRight r
  let g : E→K×ℝ := fun x=>
    (⟨x-a x • r,by
      change a (x-a x • r)=0
      rw [map_sub,map_smul,hr,smul_eq_mul,mul_one,sub_self]⟩,a x)
  have hF (z : K×ℝ) : F z=(z.1:E)+z.2 • r := rfl
  have haF (z : K×ℝ) : a (F z)=z.2 := by
    have h : a (z.1:E)=0 := z.1.2
    rw [hF,map_add,map_smul,hr,h,smul_eq_mul,mul_one,zero_add]
  have hL : Function.LeftInverse g F := by
    intro z
    apply Prod.ext
    · apply Subtype.ext
      change F z-a (F z) • r=(z.1:E)
      rw [haF,hF,add_sub_cancel_right]
    · exact haF z
  have hR : Function.RightInverse g F := by
    intro x
    change x-a x • r+a x • r=x
    exact sub_add_cancel _ _
  exact (LinearEquiv.ofBijective F.toLinearMap ⟨hL.injective,hR.surjective⟩).toContinuousLinearEquiv

theorem model_reeb_transverse_equiv_apply (a : Covector E) (r : E) (hr : a r=1)
    (z : ReebTransverseKernel a×ℝ) :
    modelReebTransverseEquiv a r hr z=(z.1:E)+z.2 • r := rfl

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_flow_model_contDiff {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A) :
    ContDiff ℝ ∞ P.flow.eval := by
  have hId : ContMDiff 𝓘(ℝ,E×ℝ) IP ∞ (id : E×ℝ→E×ℝ) := by
    have hF : ContMDiff 𝓘(ℝ,E×ℝ) IE ∞ (Prod.fst : E×ℝ→E) := contDiff_fst.contMDiff
    have hS : ContMDiff 𝓘(ℝ,E×ℝ) IR ∞ (Prod.snd : E×ℝ→ℝ) := contDiff_snd.contMDiff
    exact hF.prodMk hS
  exact (P.flow_smooth.comp hId).contDiff

omit [FiniteDimensional ℝ E] in
/-- The genuine centre jet, control of both the seed and true time at
the SAME base point; no derivatives of a substitute flow. -/
theorem actual_reeb_flow_center_fderiv
    {H : ContactStructure E M} {p : M} {A : ActualOriginalContactReebChart H p}
    (P : ActualContactReebFlowGerm A) (z : E×ℝ) :
    fderiv ℝ P.flow.eval (chartAt E p p,0) z=z.1+z.2 • A.reebField (chartAt E p p) := by
  let c := chartAt E p p
  let F := P.flow.eval
  let D : (E×ℝ)→L[ℝ]E := fderiv ℝ F (c,0)
  have hF : HasFDerivAt F D (c,0) :=
    ((actual_reeb_flow_model_contDiff P).differentiable (by simp) (c,0)).hasFDerivAt
  let j₀ : E→E×ℝ := fun x=>(x,0)
  have hj₀ : HasFDerivAt j₀ (ContinuousLinearMap.inl ℝ E ℝ) c := hasFDerivAt_prodMk_left c 0
  have hS := (hF.comp c hj₀).fderiv
  have hId : F ∘ j₀=(id : E→E) := funext P.flow.zero
  rw [hId,fderiv_id] at hS
  have h₀ (v : E) : D (v,0)=v :=
    congrArg (fun A : E→L[ℝ]E=>A v) hS.symm
  let j₁ : ℝ→E×ℝ := fun t=>(c,t)
  have hj₁ : HasFDerivAt j₁ (ContinuousLinearMap.inr ℝ E ℝ) (0:ℝ) :=
    hasFDerivAt_prodMk_right c 0
  have hT₀ : HasFDerivAt (F ∘ j₁) (D.comp (ContinuousLinearMap.inr ℝ E ℝ)) 0 :=
    hF.comp 0 hj₁
  let Y : E := P.field.atPoint (F (c,0))
  have hT₁ : HasFDerivAt (F ∘ j₁) ((1:ℝ→L[ℝ]ℝ).smulRight Y) 0 :=
    (P.flow.derivative c 0).hasFDerivAt
  have h₁pre := congrArg (fun B : ℝ→L[ℝ]E=>B 1) (hT₀.fderiv.symm.trans hT₁.fderiv)
  change D (0,1)=(1:ℝ) • Y at h₁pre
  have hY : Y=A.reebField c := by
    change (show E from P.field.atPoint (P.flow.eval (c,0)))=A.reebField c
    rw [P.flow.zero]
    exact P.field_agrees _ P.center_in_local
  have h₁ : D (0,1)=A.reebField c := by simpa only [one_smul,hY] using h₁pre
  have hDec : z=(z.1,0)+z.2 • ((0,1):E×ℝ) := by ext <;> simp [smul_eq_mul]
  change D z=_
  calc
    D z=D ((z.1,0)+z.2 • ((0,1):E×ℝ)) := congrArg D hDec
    _=z.1+z.2 • A.reebField c := by rw [map_add,map_smul,h₀,h₁]

abbrev ActualReebPlaque {H : ContactStructure E M} {p : M}
    (A : ActualOriginalContactReebChart H p) :=
  ReebTransverseKernel (chartCovector A.definingForm p (chartAt E p p))

def actualModelReebPlaqueFlow {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A)
    (z : ActualReebPlaque A×ℝ) : E :=
  P.flow.eval (chartAt E p p+(z.1:E),z.2)

omit [FiniteDimensional ℝ E] in
theorem actual_model_reeb_plaque_flow_smooth {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A) :
    ContDiff ℝ ∞ (actualModelReebPlaqueFlow P) := by
  let K := ActualReebPlaque A
  have hJ : ContDiff ℝ ∞ (fun z : K×ℝ=>(chartAt E p p+(z.1:E),z.2)) :=
    (contDiff_const.add (K.subtypeL.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  exact (actual_reeb_flow_model_contDiff P).comp hJ

theorem actual_model_reeb_plaque_flow_deriv {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A) :
    let c := chartAt E p p
    let a := chartCovector A.definingForm p c
    let r := A.reebField c
    let hn : a r=1 := (unbundleOne_apply (A.definingForm.inChart p c) r).trans
      (A.reeb_normalization c A.model_center_mem)
    HasFDerivAt (actualModelReebPlaqueFlow P)
      (modelReebTransverseEquiv a r hn : (ActualReebPlaque A×ℝ)→L[ℝ]E) 0 := by
  dsimp only
  let c := chartAt E p p
  let K := ActualReebPlaque A
  let J : K×ℝ→E×ℝ := fun z=>(c+(z.1:E),z.2)
  let L : (K×ℝ)→L[ℝ](E×ℝ) :=
    (K.subtypeL.comp (ContinuousLinearMap.fst ℝ K ℝ)).prod (ContinuousLinearMap.snd ℝ K ℝ)
  have hJ : HasFDerivAt J L 0 := by
    have hx := (K.subtypeL.hasFDerivAt (x:=0)).comp (0:K×ℝ)
      ((ContinuousLinearMap.fst ℝ K ℝ).hasFDerivAt (x:=0))
    exact hx.const_add c |>.prodMk ((ContinuousLinearMap.snd ℝ K ℝ).hasFDerivAt (x:=0))
  have he : J 0=(c,0) := by ext <;> simp [J]
  have hF : HasFDerivAt P.flow.eval (fderiv ℝ P.flow.eval (c,0)) (J 0) := by
    rw [he]
    exact ((actual_reeb_flow_model_contDiff P).differentiable (by simp) (c,0)).hasFDerivAt
  let a := chartCovector A.definingForm p c
  let r := A.reebField c
  have hn : a r=1 := (unbundleOne_apply (A.definingForm.inChart p c) r).trans
    (A.reeb_normalization c A.model_center_mem)
  let Lstar : (K×ℝ)→L[ℝ]E := modelReebTransverseEquiv a r hn
  have hEq : Lstar=(fderiv ℝ P.flow.eval (c,0)).comp L := by
    apply ContinuousLinearMap.ext
    intro z
    change modelReebTransverseEquiv a r hn z=
      fderiv ℝ P.flow.eval (c,0) ((z.1:E),z.2)
    rw [model_reeb_transverse_equiv_apply,actual_reeb_flow_center_fderiv]
  change HasFDerivAt (actualModelReebPlaqueFlow P) Lstar 0
  rw [hEq]
  exact hF.comp 0 hJ

structure ActualOriginalReebFlowbox {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A) where
  chart : OpenPartialHomeomorph (ActualReebPlaque A×ℝ) E
  source_center : 0∈chart.source
  center_value : chart 0=chartAt E p p
  forward_eq : (chart : ActualReebPlaque A×ℝ→E)=actualModelReebPlaqueFlow P
  forward_smooth : ContDiffOn ℝ ∞ chart chart.source
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  source_within_time : chart.source⊆ball 0 P.radii×ˢIoo (-P.radii) P.radii
  target_actual : chart.target⊆A.modelDomain

theorem exists_actual_original_reeb_flowbox {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A) :
    Nonempty (ActualOriginalReebFlowbox P) := by
  let c := chartAt E p p
  let K := ActualReebPlaque A
  let F : K×ℝ→E := actualModelReebPlaqueFlow P
  have hF := actual_model_reeb_plaque_flow_smooth P
  have hD := actual_model_reeb_plaque_flow_deriv P
  let e₀ := hF.contDiffAt.toOpenPartialHomeomorph F hD (by simp)
  have hO : (0:K×ℝ)∈e₀.source :=
    hF.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp)
  let Ω : Set (K×ℝ) := ball 0 P.radii×ˢIoo (-P.radii) P.radii
  have ho : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hzero : (0:K×ℝ)∈Ω := by
    change (0:K)∈ball 0 P.radii ∧ (0:ℝ)∈Ioo (-P.radii) P.radii
    exact ⟨mem_ball_self P.positive,⟨neg_lt_zero.mpr P.positive,P.positive⟩⟩
  let R : Set ((K×ℝ)→L[ℝ]E) := range ((↑) : ((K×ℝ)≃L[ℝ]E)→((K×ℝ)→L[ℝ]E))
  let S := Ω∩(fderiv ℝ F) ⁻¹' R
  have hS : IsOpen S :=
    ho.inter (ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv (by simp)))
  have h0S : (0:K×ℝ)∈S := ⟨hzero,by
    change fderiv ℝ F 0∈R
    rw [hD.fderiv]
    exact mem_range_self _⟩
  let e := e₀.restrOpen S hS
  have hSource : e.source=e₀.source∩S := e₀.restrOpen_source S hS
  have hAt : (0:K×ℝ)∈e.source := hSource.symm ▸ ⟨hO,h0S⟩
  have he : (e : K×ℝ→E)=F := rfl
  have hF0 : F 0=c := by
    change P.flow.eval (c+(0:K),0)=c
    rw [Submodule.coe_zero,add_zero,P.flow.zero]
  have hTarget : e.target⊆A.modelDomain := by
    intro x hx
    let z := e.symm x
    have hz : z∈e.source := e.map_target hx
    rw [hSource] at hz
    have hv : c+(z.1:E)∈ball c P.radii := by
      have hd := hz.2.1.1
      change dist (c+(z.1:E)) c<P.radii
      rw [dist_eq_norm,add_sub_cancel_left]
      simpa only [mem_ball,dist_zero_right,Submodule.norm_coe] using hd
    have hg := P.local_in_model (P.flow_stays _ hv _ hz.2.1.2)
    have hEq : x=F z := (e.right_inv hx).symm.trans (congrFun he z)
    exact hEq.symm ▸ hg
  have hInv : ContDiffOn ℝ ∞ e.symm e.target := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hz : e.symm x∈e.source := e.map_target hx
    rw [hSource] at hz
    obtain ⟨T,hT⟩ := hz.2.2
    have hJ : HasFDerivAt F (T : (K×ℝ)→L[ℝ]E) (e.symm x) := by
      rw [hT]
      exact (hF.differentiable (by simp) _).hasFDerivAt
    rw [←he] at hJ
    exact e.contDiffAt_symm hx hJ (he.symm ▸ hF.contDiffAt)
  exact ⟨⟨e,hAt,(congrFun he 0).trans hF0,he,he.symm ▸ hF.contDiffOn,hInv,
    fun _ hz=>(hSource ▸ hz).2.1,hTarget⟩⟩

#print axioms model_reeb_transverse_equiv_apply
#print axioms actual_reeb_flow_model_contDiff
#print axioms actual_reeb_flow_center_fderiv
#print axioms actual_model_reeb_plaque_flow_deriv
#print axioms exists_actual_original_reeb_flowbox
end CannasHarness.Smooth.Ch10ActualContactReebFlowbox

