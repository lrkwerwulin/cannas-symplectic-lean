import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.CodexAIGCUnnumbered29TorusSmooth
import CannasHarness.CodexAIGCUnnumbered29SmoothAtlas
import CannasHarness.CodexAIGCUnnumbered29ResidualChart
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Jointly smooth residual torus action on the actual Delzant quotient

Cannas da Silva §29.1. The action is diagonal in every actual vertex
chart, with the explicitly verified integer monomial characters.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

theorem ch29ResidualChartCharacter_contMDiff
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    letI := ch29TorusChartedSpace n
    ContMDiff 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,ℂ) ∞
      (fun t : Fin n → Circle ↦ (ch29ResidualChartCharacter b t i : ℂ)) := by
  letI := ch29TorusChartedSpace n
  exact ch29Circle_contMDiff_coe.comp
    (ch29TorusMonomial_contMDiff (fun j ↦ b.equivFun (Pi.basisFun ℤ (Fin n) j) i))

/-- On any actual vertex source, the residual action stays in the same
patch and its chart expression is the exact monomial diagonal action. -/
theorem ch29ResidualPartialChart_apply (c : Ch29VertexChartData v bounds)
    (ht : Function.Surjective (torusProjection v)) (t : Fin n → Circle)
    (p : ch29KernelOrbitQuotient v bounds) (hp : p ∈ (ch29VertexPartialHomeomorph c).source) :
    ch29ResidualOnClasses v bounds ht t p ∈ (ch29VertexPartialHomeomorph c).source ∧
      ch29VertexPartialHomeomorph c (ch29ResidualOnClasses v bounds ht t p) =
        fun i ↦ (ch29ResidualChartCharacter c.basis t i : ℂ) *
          ch29VertexPartialHomeomorph c p i := by
  let C := ch29VertexPartialHomeomorph c
  have hp' : p ∈ ch29VertexQuotientPatch v bounds c.face := by
    rwa [ch29VertexPartialHomeomorph_source] at hp
  let e := ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec
  let w := e ⟨p,hp'⟩
  have he : (e.symm w).1 = p := congrArg Subtype.val (e.symm_apply_apply ⟨p,hp'⟩)
  obtain ⟨q, hq, hchart⟩ := ch29ResidualChart_intertwines v bounds c.face c.basis c.basis_spec ht t w
  change q.1 = ch29ResidualOnClasses v bounds ht t (e.symm w).1 at hq
  rw [he] at hq
  have hsource : ch29ResidualOnClasses v bounds ht t p ∈ C.source := by
    change ch29ResidualOnClasses v bounds ht t p ∈ (ch29VertexPartialHomeomorph c).source
    rw [ch29VertexPartialHomeomorph_source, ← hq]
    exact q.2
  refine ⟨hsource, ?_⟩
  rw [ch29VertexPartialHomeomorph_apply c p hp', ← hq,
    ch29VertexPartialHomeomorph_apply c q.1 q.2]
  exact hchart

/-- The genuine residual torus action on the quotient is jointly smooth
in the actual finite product torus charts and vertex quotient atlas. -/
theorem ch29ResidualOnClasses_jointlySmooth
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) :
    letI := ch29TorusChartedSpace n
    letI := ch29VertexChartedSpace hD hF
    ContMDiff (𝓘(ℝ,ch29TorusModel n).prod 𝓘(ℝ,Fin n → ℂ)) 𝓘(ℝ,Fin n → ℂ) ∞
      (fun tp : (Fin n → Circle) × ch29KernelOrbitQuotient v bounds ↦
        ch29ResidualOnClasses v bounds ht tp.1 tp.2) := by
  letI := ch29TorusChartedSpace n
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexIsManifold hD hF
  intro p
  let E := Fin n → ℂ
  let M := ch29KernelOrbitQuotient v bounds
  let I := 𝓘(ℝ,E)
  let J := 𝓘(ℝ,ch29TorusModel n)
  let A : (Fin n → Circle) × M → M :=
    fun q ↦ ch29ResidualOnClasses v bounds ht q.1 q.2
  have hm : chartAt E p.2 ∈ atlas E M := chart_mem_atlas E p.2
  obtain ⟨c,hc⟩ := hm
  let C := ch29VertexPartialHomeomorph c
  have hp : p.2 ∈ C.source := by
    change p.2 ∈ (ch29VertexPartialHomeomorph c).source
    rw [hc]
    exact mem_chart_source E p.2
  let F : (Fin n → Circle) × M → E :=
    fun q i ↦ (ch29ResidualChartCharacter c.basis q.1 i : ℂ) * C q.2 i
  have hchart (q : (Fin n → Circle) × M) (hq : q.2 ∈ C.source) :
      A q ∈ C.source ∧ C (A q) = F q :=
    ch29ResidualPartialChart_apply c ht q.1 q.2 hq
  have hpT : F p ∈ C.target := (hchart p hp).2 ▸ C.map_source (hchart p hp).1
  have hma : C ∈ atlas E M := ⟨c,rfl⟩
  have hmax : C ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (I := I) hma
  have hC : ContMDiffAt I I ∞ C p.2 := contMDiffAt_of_mem_maximalAtlas hmax hp
  have hCi : ContMDiffAt I I ∞ C.symm (F p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hmax hpT
  have hF' : ContMDiffAt (J.prod I) I ∞ F p := by
    apply contMDiffAt_pi_space.mpr
    intro i
    let pr : E →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have ha : ContMDiffAt (J.prod I) 𝓘(ℝ,ℂ) ∞
        (fun q : (Fin n → Circle) × M ↦ (ch29ResidualChartCharacter c.basis q.1 i : ℂ)) p :=
      (ch29ResidualChartCharacter_contMDiff c.basis i p.1).comp p contMDiffAt_fst
    have hb : ContMDiffAt (J.prod I) 𝓘(ℝ,ℂ) ∞
        (fun q : (Fin n → Circle) × M ↦ C q.2 i) p :=
      pr.contDiff.contDiffAt.contMDiffAt.comp p (hC.comp p contMDiffAt_snd)
    have hm : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ × ℂ ↦ z.1 * z.2)
        ((ch29ResidualChartCharacter c.basis p.1 i : ℂ), C p.2 i) :=
      contDiff_mul.contDiffAt.contMDiffAt
    exact hm.comp p (ha.prodMk_space hb)
  change ContMDiffAt (J.prod I) I ∞ A p
  apply (hCi.comp p hF').congr_of_eventuallyEq
  have he : ∀ᶠ q : (Fin n → Circle) × M in 𝓝 p, q.2 ∈ C.source :=
    continuous_snd.continuousAt (C.open_source.mem_nhds hp)
  filter_upwards [he] with q hq
  change A q = C.symm (F q)
  rw [← (hchart q hq).2, C.left_inv (hchart q hq).1]

/-- The actual residual action, bundled in the project SmoothAction API. -/
def ch29ResidualSmoothAction
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) :
    letI := ch29TorusChartedSpace n
    letI := ch29VertexChartedSpace hD hF
    CannasHarness.Smooth.SmoothAction (ch29TorusModel n) (Fin n → Circle)
      (Fin n → ℂ) (ch29KernelOrbitQuotient v bounds) :=
  letI := ch29TorusChartedSpace n
  letI := ch29VertexChartedSpace hD hF
  { action := ch29ResidualOnClasses v bounds ht
    one := (ch29ResidualOnClasses_laws v bounds ht).1
    mul := (ch29ResidualOnClasses_laws v bounds ht).2
    smooth := ch29ResidualOnClasses_jointlySmooth hD hF ht }

#print axioms ch29ResidualChartCharacter_contMDiff
#print axioms ch29ResidualPartialChart_apply
#print axioms ch29ResidualOnClasses_jointlySmooth
#print axioms ch29ResidualSmoothAction

end CannasHarness.Delzant
