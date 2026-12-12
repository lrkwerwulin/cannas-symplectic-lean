import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IF" => 𝓘(ℝ,E×ℝ)
instance (priority:=10) timeProductChart : ChartedSpace (E×ℝ) (M×ℝ) := prodChartedSpace E M ℝ ℝ
instance timeProductManifoldProd : IsManifold IP ∞ (M×ℝ) := IsManifold.prod (I:=IE) (I':=IR) M ℝ
instance timeProductManifold : IsManifold IF ∞ (M×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact timeProductManifoldProd
abbrev ActualTimeField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ℝ → (x : M) → TangentSpace 𝓘(ℝ,E) x
omit [IsManifold IE ∞ M] in
def SmoothTimeField (V : ActualTimeField E M) : Prop :=
  ContMDiff IP (IE).tangent ∞ (fun q : M×ℝ => (⟨q.1,V q.2 q.1⟩ : TangentBundle IE M))
def scalarTimeField (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b) : SmoothVectorField ℝ ℝ := by
  let g : ℝ→ModelProd ℝ ℝ := fun t=>(t,b t)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR ((IR).prod IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk hb).contMDiff
  exact ⟨b,contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hg⟩
omit [IsManifold IE ∞ M] in
private theorem relabel_section {J K : ModelWithCorners ℝ (E×ℝ) (E×ℝ)}
    [IsManifold J ∞ (M×ℝ)] [IsManifold K ∞ (M×ℝ)]
    (hJK : J=K) (Y : M×ℝ→E×ℝ)
    (hY : ContMDiff J J.tangent ∞ (fun q : M×ℝ => (⟨q,Y q⟩ : TangentBundle J (M×ℝ)))) :
    ContMDiff K K.tangent ∞ (fun q : M×ℝ => (⟨q,Y q⟩ : TangentBundle K (M×ℝ))) := by
  subst K
  exact hY
def timeSuspension (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) : SmoothVectorField (E×ℝ) (M×ℝ) := by
  letI hMP : IsManifold IP ∞ (M×ℝ) := IsManifold.prod (I:=IE) (I':=IR) M ℝ
  letI hMF : IsManifold IF ∞ (M×ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hMP
  have hU : ContMDiff IP (IE).tangent ∞ (fun q : M×ℝ => (⟨q.1,V q.2 q.1⟩ : TangentBundle IE M)) := hV
  have hTan : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  let k : M×ℝ→ModelProd ℝ ℝ := fun q => (q.2,c q.1)
  have hR : ContMDiff IP (IR).tangent ∞ k := by
    change ContMDiff IP (ModelWithCorners.prod IR IR) ∞ k
    have hs : ContMDiff IP IR ∞ (Prod.snd : M×ℝ→ℝ) := contMDiff_snd
    have hf : ContMDiff IP IE ∞ (Prod.fst : M×ℝ→M) := contMDiff_fst
    have h := hs.prodMk (hc.comp hf)
    rw [chartedSpaceSelf_prod] at h
    exact h
  have hW : ContMDiff IP (IR).tangent ∞
      (fun q : M×ℝ => (⟨q.2,c q.1⟩ : TangentBundle IR ℝ)) := by
    change ContMDiff IP (IR).tangent ∞ ((tangentBundleModelSpaceHomeomorph IR).symm ∘ k)
    exact hTan.comp hR
  let e := equivTangentBundleProd IE M IR ℝ
  have he : ContMDiff (ModelWithCorners.prod (IE).tangent (IR).tangent) (IP).tangent ∞ e.symm :=
    contMDiff_equivTangentBundleProd_symm
  have h := he.comp (hU.prodMk hW)
  exact ⟨fun q => (V q.2 q.1,c q.1), relabel_section (J:=IP) (K:=IF) modelWithCornersSelf_prod.symm
    (fun q => (V q.2 q.1,c q.1)) h⟩
theorem timeSuspension_eval (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) (q : M×ℝ) :
    (show E×ℝ from (timeSuspension V hV c hc).atPoint q)=(V q.2 q.1,c q.1) := rfl
theorem smoothTimeField_smulSpace (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) : SmoothTimeField (fun t x => c x • V t x) := by
  intro q
  let e := trivializationAt E (TangentSpace IE) q.1
  let G : M×ℝ→TangentBundle IE M := fun z => ⟨z.1,V z.2 z.1⟩
  let F : M×ℝ→TangentBundle IE M := fun z => ⟨z.1,c z.1 • V z.2 z.1⟩
  have hU : IsOpen (e.baseSet×ˢ(univ:Set ℝ)) := e.open_baseSet.prod isOpen_univ
  have hq : q∈e.baseSet×ˢ(univ:Set ℝ) := ⟨mem_chart_source _ _,mem_univ _⟩
  have hG := (e.contMDiffAt_iff (show G q∈e.source from hq.1)).mp (hV q)
  have hCo : ContMDiffAt IP IE ∞ (fun z : M×ℝ => c z.1 • (e (G z)).2) q :=
    (hc.contMDiffAt.comp q contMDiffAt_fst).smul hG.2
  have he : (fun z => (e (F z)).2) =ᶠ[𝓝 q] (fun z => c z.1 • (e (G z)).2) := by
    filter_upwards [hU.mem_nhds hq] with z hz
    have hG' := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hz.1 (V z.2 z.1)
    have hF' := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hz.1 (c z.1 • V z.2 z.1)
    change (e (F z)).2=c z.1 • (e (G z)).2
    rw [←hG',←hF',ContinuousLinearMap.map_smul_of_tower]
  exact (e.contMDiffAt_iff (show F q∈e.source from hq.1)).mpr
    ⟨contMDiffAt_fst,hCo.congr_of_eventuallyEq he⟩
end CannasHarness.Smooth.Ch06ActualTimeFlow
