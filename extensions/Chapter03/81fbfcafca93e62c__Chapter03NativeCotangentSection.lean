import CannasHarness.Chapter09CanonicalZeroSection
import CannasHarness.Chapter09NormalChartMetric
import CannasHarness.Chapter09NormalLiftCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03NativeCotangentSection
open Ch09CanonicalZeroSection Ch09NormalChartMetric Ch09NormalLiftCharts
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ E):=inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ E):=inferInstance

def oneCovector : (E [⋀^Fin 1]→L[ℝ]ℝ)≃ₗᵢ[ℝ]StrongDual ℝ E:=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm

omit [FiniteDimensional ℝ E] in
theorem oneCovector_value (A : E [⋀^Fin 1]→L[ℝ]ℝ) (vs : Fin 1→E) :
    oneCovector A (vs 0)=A vs := by
  change A (fun _ : Fin 1=>vs 0)=A vs
  apply congrArg A
  funext i
  exact congrArg vs (Subsingleton.elim _ _)

omit [FiniteDimensional ℝ E] in
theorem covector_frame (p : M) (η : CM) (hp : η.proj∈(chartAt E p).source) :
    covectorChart p η=(show StrongDual ℝ E from η.snd).comp (chartFrame p η.proj hp).toContinuousLinearMap := by
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ η.proj
    (η.snd ((trivializationAt E (TangentSpace IE) p).symmL ℝ η.proj u))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  exact congrArg (fun A : E→L[ℝ]E=>η.snd (A u)) (chartFrame_symmL p η.proj hp)

omit [FiniteDimensional ℝ E] in
/-- The actual original cotangent-section bundle coordinate is exactly
the native one-form inverse-chart coefficient, not an extra dictionary premise. -/
theorem section_coordinate (μ : Form E M 1) (p q : M) (hq : q∈(chartAt E p).source) :
    covectorChart p (cotangentSection μ q)=oneCovector (μ.inChart p ((chartAt E p) q)) := by
  rw [covector_frame p (cotangentSection μ q) hq]
  ext u
  change (show E [⋀^Fin 1]→L[ℝ]ℝ from μ q) (fun _=>chartFrame p q hq u)=
    (show E [⋀^Fin 1]→L[ℝ]ℝ from μ ((chartAt E p).symm ((chartAt E p) q)))
      (fun _=>mfderiv IE IE (chartAt E p).symm ((chartAt E p) q) u)
  rw [(chartAt E p).left_inv hq,chartFrame_apply]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the ACTUAL section follows from original one-form
smoothness in all genuine native cotangent bundle charts. -/
theorem cotangentSection_smooth (μ : Form E M 1) (hμ : μ.IsSmooth) :
    ContMDiff IE IC ∞ (cotangentSection μ) := by
  intro p
  rw [modelWithCornersSelf_prod]
  apply (contMDiffAt_hom_bundle (IB := IE) (IM := IE) (n := ∞) (cotangentSection μ)).mpr
  refine ⟨contMDiffAt_id,?_⟩
  have hcoef : ContDiffAt ℝ ∞ (fun y : E=>oneCovector (μ.inChart p y)) ((chartAt E p) p) :=
    (oneCovector (E := E)).contDiff.contDiffAt.comp _
      ((hμ p).contDiffAt ((chartAt E p).open_target.mem_nhds (mem_chart_target E p)))
  have hc : ContMDiffAt IE IE ∞ (chartAt E p) p:=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)
  have hs : ContMDiffAt IE 𝓘(ℝ,StrongDual ℝ E) ∞
      (fun q : M=>oneCovector (μ.inChart p ((chartAt E p) q))) p:=hcoef.contMDiffAt.comp p hc
  apply hs.congr_of_eventuallyEq
  have hn : ∀ᶠ q : M in 𝓝 p,q∈(chartAt E p).source:=
    (chartAt E p).open_source.mem_nhds (mem_chart_source E p)
  exact hn.mono (fun q hq=>section_coordinate μ p q hq)

omit [FiniteDimensional ℝ E] in
/-- Exact original Proposition3.4. Native chain rule computes actual
projection composed with original section as identity. No pullback or
derivative identity, smooth section, or graph atlas is assumed. -/
theorem proposition_3_4 (μ : Form E M 1) : sectionPullbackTautologicalStatement μ := by
  intro hμ
  have hs:=cotangentSection_smooth μ hμ
  have hf : (fun z : CM=>z.proj) ∘ cotangentSection μ=id:=rfl
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  have hd : (mfderiv IE IE ((fun z : CM=>z.proj) ∘ cotangentSection μ) p : E→L[ℝ]E)=
      (mfderiv IC IE (fun z : CM=>z.proj) (cotangentSection μ p) : CotangentModel E→L[ℝ]E).comp
        (mfderiv IE IC (cotangentSection μ) p : E→L[ℝ]CotangentModel E):=
    mfderiv_comp p ((projection_smooth (F := E) (N := M)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  rw [hf,mfderiv_id] at hd
  change oneCovector (show E [⋀^Fin 1]→L[ℝ]ℝ from μ p)
    ((mfderiv IC IE (fun z : CM=>z.proj) (cotangentSection μ p) : CotangentModel E→L[ℝ]E)
      ((mfderiv IE IC (cotangentSection μ) p : E→L[ℝ]CotangentModel E) (vs 0)))=μ p vs
  have hv:=congrArg (fun A : E→L[ℝ]E=>A (vs 0)) hd
  change vs 0=(mfderiv IC IE (fun z : CM=>z.proj) (cotangentSection μ p) : CotangentModel E→L[ℝ]E)
      ((mfderiv IE IC (cotangentSection μ) p : E→L[ℝ]CotangentModel E) (vs 0)) at hv
  rw [←hv,oneCovector_value]
  rfl

#print axioms oneCovector_value
#print axioms covector_frame
#print axioms section_coordinate
#print axioms cotangentSection_smooth
#print axioms proposition_3_4
end CannasHarness.Smooth.Ch03NativeCotangentSection
