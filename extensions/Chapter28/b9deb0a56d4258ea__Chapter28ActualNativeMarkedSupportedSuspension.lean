import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Bundle Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension
open CannasHarness.Smooth
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem actual_native_clock_section_one :
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞
      (fun t : ℝ↦(⟨t,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
  let g : ℝ→ModelProd ℝ ℝ := fun t↦(t,1)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR ((IR).prod IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have he : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact he.comp hg

private theorem actual_native_spacetime_section_relabel
    {EF Q : Type} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [TopologicalSpace Q] [ChartedSpace EF Q]
    (I J : ModelWithCorners ℝ EF EF) [IsManifold I ∞ Q] [IsManifold J ∞ Q]
    (h : I=J) (S : Set Q) (X : Q→EF)
    (hX : ContMDiffOn I (I).tangent ∞ (fun q : Q↦(⟨q,X q⟩ : TangentBundle I Q)) S) :
    ContMDiffOn J (J).tangent ∞ (fun q : Q↦(⟨q,X q⟩ : TangentBundle J Q)) S := by
  subst J
  exact hX

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,E×ℝ)
local instance productCharts : ChartedSpace (E×ℝ) (M×ℝ) := prodChartedSpace E M ℝ ℝ

/-- The true time-trivial lift of a smooth map acts on the actual
native clock product jet by its spatial derivative and identity
on the clock component, not by a supplied block derivative. -/
theorem actualNativeMarkedClockLift_jet (f : M→M) (hf : ContMDiff IE IE ∞ f)
    (q : M×ℝ) (u : E×ℝ) :
    (show E×ℝ from mfderiv IT IT (fun z : M×ℝ↦(f z.1,z.2)) q u)=
      ((show E→L[ℝ]E from mfderiv IE IE f q.1) u.1,u.2) := by
  rw [modelWithCornersSelf_prod]
  let A : E→L[ℝ]E := mfderiv IE IE f q.1
  let F := ContinuousLinearMap.fst ℝ E ℝ
  let S := ContinuousLinearMap.snd ℝ E ℝ
  have hF : HasMFDerivAt IP IE (Prod.fst : M×ℝ→M) q F := hasMFDerivAt_fst q
  have hS : HasMFDerivAt IP IR (Prod.snd : M×ℝ→ℝ) q S := hasMFDerivAt_snd q
  have hA : HasMFDerivAt IE IE f q.1 A := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt IP IP (fun z : M×ℝ↦(f z.1,z.2)) q ((A.comp F).prod S) :=
    (hA.comp q hF).prodMk hS
  exact congrArg (fun B : (E×ℝ)→L[ℝ](E×ℝ)↦B u) hD.mfderiv

variable [IsManifold 𝓘(ℝ,E) ∞ M]
local instance productModelSmooth : IsManifold IP ∞ (M×ℝ) :=
  IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ
local instance selfProductModelSmooth : IsManifold IT ∞ (M×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ

/-- The actual cutoff suspension of a locally smooth field; its
clock speed is the same cutoff, so no compact clock assumption or
extension of the uncut field outside its regular locus is needed. -/
def actualNativeMarkedSupportedSuspension
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U) :
    SmoothVectorField (E×ℝ) (M×ℝ) := by
  let V : M×ℝ→E×ℝ := fun q↦(X q.2 q.1,1)
  have hS : ContMDiff IP (IR).tangent ∞
      (fun q : M×ℝ↦(⟨q.2,(1:ℝ)⟩ : TangentBundle IR ℝ)) :=
    actual_native_clock_section_one.comp contMDiff_snd
  let e := equivTangentBundleProd IE M IR ℝ
  have he : ContMDiff ((IE).tangent.prod (IR).tangent) (IP).tangent ∞ e.symm :=
    contMDiff_equivTangentBundleProd_symm
  have hV₀ : ContMDiffOn IP (IP).tangent ∞
      (fun q : M×ℝ↦(⟨q,V q⟩ : TangentBundle IP (M×ℝ))) U :=
    he.comp_contMDiffOn (hX.prodMk hS.contMDiffOn)
  have hV : ContMDiffOn IT (IT).tangent ∞
      (fun q : M×ℝ↦(⟨q,V q⟩ : TangentBundle IT (M×ℝ))) U :=
    @actual_native_spacetime_section_relabel (E×ℝ) (M×ℝ) _ _ _ productCharts
      IP IT productModelSmooth selfProductModelSmooth modelWithCornersSelf_prod.symm U V hV₀
  have hbc : ContMDiff IT IR ∞ b := by
    rw [modelWithCornersSelf_prod]
    exact hb
  exact ⟨fun q↦b q • V q,hbc.contMDiffOn.smul_section_of_tsupport hU hBU hV⟩

theorem actualNativeMarkedSupportedSuspension_compact
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (hK : IsCompact (tsupport b)) :
    IsCompact (closure {q | (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU).atPoint q≠0}) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro q hq
  apply subset_closure
  intro hbz
  exact hq (by change b q • (X q.2 q.1,(1:ℝ))=0; rw [hbz,zero_smul])

theorem actualNativeMarkedSupportedSuspension_covariant
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (f : M→M) (hf : ContMDiff IE IE ∞ f)
    (hbEq : ∀ q : M×ℝ,b (f q.1,q.2)=b q)
    (hXEq : ∀ q : M×ℝ,q∈U → X q.2 (f q.1)=
      (show E→L[ℝ]E from mfderiv IE IE f q.1) (X q.2 q.1))
    (q : M×ℝ) :
    let a : M×ℝ→M×ℝ := fun p↦(f p.1,p.2)
    let V := actualNativeMarkedSupportedSuspension X U hU hX b hb hBU
    (show E×ℝ from V.atPoint (a q))=
      (show (E×ℝ)→L[ℝ](E×ℝ) from mfderiv IT IT a q) (V.atPoint q) := by
  dsimp only
  let V := actualNativeMarkedSupportedSuspension X U hU hX b hb hBU
  have hJet := actualNativeMarkedClockLift_jet f hf q (show E×ℝ from V.atPoint q)
  refine Eq.trans ?_ hJet.symm
  let F : E→L[ℝ]E := mfderiv IE IE f q.1
  change b (f q.1,q.2) • (X q.2 (f q.1),(1:ℝ))=
    (F (b q • X q.2 q.1),b q • (1:ℝ))
  rw [hbEq,map_smul]
  by_cases h : b q=0
  · simp [h]
    rfl
  · have hx := hXEq q (hBU (subset_closure h))
    change X q.2 (f q.1)=F (X q.2 q.1) at hx
    rw [hx]
    rfl

end CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension
