import CannasHarness.CodexAIGCVariation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05NativeCriticalSelector
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE"  =>  𝓘(ℝ,E)
local notation "IR"  =>  𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

omit [FiniteDimensional ℝ E] in
/-- Vanishing in an actual coordinate chart is precisely native criticality. -/
theorem coordinate_critical_iff (g : M→ℝ) (hg : ContMDiff IE IR ∞ g)
    (q : M) (v : E) (hv : v∈(chartAt E q).target) :
    fderiv ℝ (g∘(chartAt E q).symm) v=0 ↔
      mfderiv IE IR g ((chartAt E q).symm v)=0 := by
  let e:=chartAt E q
  have he:=mdifferentiable_chart (I:=IE) q
  have hs:=he.symm.mdifferentiableAt hv
  have hd:=hg.contMDiffAt (x:=e.symm v) |>.mdifferentiableAt (by simp)
  have hh:=mfderiv_comp v hd hs
  rw [mfderiv_eq_fderiv] at hh
  constructor
  · intro h
    have hcomp : (show E→L[ℝ]ℝ from mfderiv IE IR g (e.symm v)).comp
        (show E→L[ℝ]E from mfderiv IE IE e.symm v)=0 := by
      rw [←hh];exact h
    ext u
    obtain ⟨w,hw⟩:=he.symm.mfderiv_surjective hv u
    have ht:=congrArg (fun A:E→L[ℝ]ℝ => A w) hcomp
    have hw' : (show E→L[ℝ]E from mfderiv IE IE e.symm v) w=u := hw
    change (show E→L[ℝ]ℝ from mfderiv IE IR g (e.symm v))
      ((show E→L[ℝ]E from mfderiv IE IE e.symm v) w)=0 at ht
    rw [hw'] at ht
    exact ht
  · intro h
    rw [hh,h,ContinuousLinearMap.zero_comp]


section Parameter
variable {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [TopologicalSpace P] [ChartedSpace A P]
  [IsManifold 𝓘(ℝ,A) ∞ P]
local notation "IA"  =>  𝓘(ℝ,A)
local instance parameterProductCharts : ChartedSpace (A×E) (P×M) := by
  change ChartedSpace (ModelProd A E) (P×M)
  infer_instance

/-- The given unique nondegenerate critical selector is genuinely smooth.
The local selector is constructed by the Banach implicit function theorem;
no continuity or smoothness of the given selector is an assumption. -/
theorem smooth_unique_nondegenerate_critical (F : P×M→ℝ)
    (hF : ContMDiff 𝓘(ℝ,A×E) IR ∞ F) (z : P→M)
    (hz : ∀ p : P, IsNondegenerateCriticalPoint (E:=E) (fun w : M => F (p,w)) (z p) ∧
      ∀ w : M,mfderiv IE IR (fun r : M => F (p,r)) w=0→w=z p) :
    ContMDiff IA IE ∞ z := by
  letI : CompleteSpace A:=FiniteDimensional.complete ℝ A
  letI : CompleteSpace E:=FiniteDimensional.complete ℝ E
  have hF' : ContMDiff ((IA).prod IE) IR ∞ F := by
    rwa [modelWithCornersSelf_prod] at hF
  have hslice (p : P) : ContMDiff IE IR ∞ (fun w : M => F (p,w)) :=
    hF'.comp (contMDiff_const.prodMk contMDiff_id)
  intro p
  let e:=chartAt A p
  let c:=chartAt E (z p)
  let u : A×E := (e p,c (z p))
  have hep : ContMDiffAt IA IA ∞ e p :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source A p)
  have hei : ContMDiffAt IA IA ∞ e.symm (e p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p)
      (e.map_source (mem_chart_source A p))
  have hci : ContMDiffAt IE IE ∞ c.symm (c (z p)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (z p))
      (c.map_source (mem_chart_source E (z p)))
  let Fc : A×E→ℝ:=fun uv => F (e.symm uv.1,c.symm uv.2)
  have hFc : ContDiffAt ℝ ∞ Fc u := by
    have he1 : ContMDiffAt ((IA).prod IE) IA ∞ (fun uv:A×E => e.symm uv.1) u :=
      hei.comp u contMDiffAt_fst
    have hc2 : ContMDiffAt ((IA).prod IE) IE ∞ (fun uv:A×E => c.symm uv.2) u :=
      hci.comp u contMDiffAt_snd
    have hn : ContMDiffAt ((IA).prod IE) IR ∞ Fc u :=
      (hF'.contMDiffAt).comp u (he1.prodMk hc2)
    simpa only [mfld_simps,Prod.map_id,Set.range_id,contDiffWithinAt_univ] using (contMDiffAt_iff.mp hn).2
  let G : A×E→(E→L[ℝ]ℝ):=fun uv => fderiv ℝ (fun w:E => Fc (uv.1,w)) uv.2
  have hG : ContDiffAt ℝ ∞ G u := by
    have ht : ContDiffAt ℝ ∞ (fun v:(A×E)×E => Fc (v.1.1,v.2)) (u,u.2) := by
      apply ContDiffAt.comp (𝕜:=ℝ) (n:=∞) (g:=Fc)
        (f:=fun v:(A×E)×E => (v.1.1,v.2)) (u,u.2)
      · exact hFc
      · exact contDiffAt_fst.fst.prodMk contDiffAt_snd
    exact ht.fderiv contDiffAt_snd (by simp)
  have hfix : (fun v:E => Fc (e p,v))=(fun w:M => F (p,w))∘c.symm := by
    funext v
    simp only [Fc,Function.comp_apply,e.left_inv (mem_chart_source A p)]
  have hgfix : (fun v:E => G (e p,v))=fderiv ℝ ((fun w:M => F (p,w))∘c.symm) := by
    funext v
    change fderiv ℝ (fun w:E => Fc (e p,w)) v=_
    rw [hfix]
  have hGzero : G u=0 := by
    change fderiv ℝ (fun w:E => Fc (e p,w)) (c (z p))=0
    rw [hfix]
    exact (coordinate_critical_iff (fun w:M => F (p,w)) (hslice p)
      (z p) (c (z p)) (c.map_source (mem_chart_source E (z p)))).2
      (by
        change mfderiv IE IR (fun w:M => F (p,w)) (c.symm (c (z p)))=0
        rw [c.left_inv (mem_chart_source E (z p))]
        exact (hz p).1.1)
  have hin : HasFDerivAt (fun v:E => (e p,v)) (ContinuousLinearMap.inr ℝ A E) (c (z p)) := by
    apply ((hasFDerivAt_const (e p) (c (z p))).prodMk (hasFDerivAt_id (c (z p)))).congr_fderiv
    ext v <;> rfl
  have hpart : (fderiv ℝ G u).comp (ContinuousLinearMap.inr ℝ A E)=
      fderiv ℝ (fun v:E => G (e p,v)) (c (z p)) :=
    (hG.differentiableAt (by simp) |>.hasFDerivAt.comp (c (z p)) hin).fderiv.symm
  have hi : ((fderiv ℝ G u).comp (ContinuousLinearMap.inr ℝ A E)).IsInvertible := by
    rw [hpart,hgfix]
    exact ⟨(LinearEquiv.ofBijective _ (hz p).1.2).toContinuousLinearEquiv,rfl⟩
  let ψ : A→E:=hG.implicitFunction (by simp) hi
  have hψ : ContDiffAt ℝ ∞ ψ (e p):=hG.contDiffAt_implicitFunction (by simp) hi
  have hψself : ψ (e p)=c (z p):=hG.implicitFunction_apply_self (by simp) hi
  have hψeq : ∀ᶠ a in 𝓝 (e p),G (a,ψ a)=0 := by
    simpa only [hGzero] using hG.eventually_apply_implicitFunction (by simp) hi
  have hψtarget : ∀ᶠ a in 𝓝 (e p),ψ a∈c.target :=
    hψ.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds (by rw [hψself];exact c.map_source (mem_chart_source E (z p))))
  have hlocal : ∀ᶠ a in 𝓝 (e p),c.symm (ψ a)=z (e.symm a) := by
    filter_upwards [hψeq,hψtarget] with a ha hca
    apply (hz (e.symm a)).2
    apply (coordinate_critical_iff (fun w:M => F (e.symm a,w)) (hslice (e.symm a)) (z p) (ψ a) hca).1
    exact ha
  have hcψ : ContMDiffAt IA IE ∞ (c.symm∘ψ) (e p) := by
    apply ContMDiffAt.comp (g:=c.symm) (e p) ?_ hψ.contMDiffAt
    simpa only [hψself] using hci
  apply (hcψ.comp p hep).congr_of_eventuallyEq
  filter_upwards [hep.continuousAt.eventually hlocal,
    e.open_source.mem_nhds (mem_chart_source A p)] with a ha has
  simpa only [Function.comp_apply,e.left_inv has] using ha.symm
end Parameter

#print axioms coordinate_critical_iff
#print axioms smooth_unique_nondegenerate_critical
end CannasHarness.Smooth.Ch05NativeCriticalSelector
