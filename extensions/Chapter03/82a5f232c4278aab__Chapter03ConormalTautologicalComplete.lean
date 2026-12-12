import CannasHarness.Chapter09CanonicalZeroSection
import CannasHarness.Chapter09ActualTubularContraction
import CannasHarness.CodexAIGCLagrangian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03ConormalTautologicalComplete
open Ch09CanonicalZeroSection Ch09ActualTubularContraction
variable {E F G M N Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold 𝓘(ℝ,G) ∞ Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IG" => 𝓘(ℝ,G)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "C" => CotangentBundle E M
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ Z] in
/-- The actual smooth base factorization of ANY true native smooth
map into the literal conormal subset. Original proper tubular geometry
CONSTRUCTS the factor; it is not supplied as a tangent-range premise.
Empty source/submanifold cases are handled without Nonempty. -/
theorem conormal_base_factorization (S : ClosedSubmanifold F N E M)
    (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    ∃ g : Z→N,ContMDiff IG IF ∞ g ∧ S.inclusion ∘ g=(fun z : Z=>(f z).proj) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · letI:=hN
    have hZ (z : Z) : False := by
      obtain ⟨q,_,_⟩:=hmem z
      exact isEmptyElim q
    exact ⟨fun z=>(hZ z).elim,(fun z=>(hZ z).elim),funext (fun z=>(hZ z).elim)⟩
  · letI:=hN
    obtain ⟨U,hU,hiU,r,H,hr,_,hEnd,_,hFix⟩:=exists_original_tubular_retraction S
    have h0 : (0 : ℝ)∈timeInterval:=by norm_num [timeInterval]
    have hrS (q : N) : r (S.inclusion q)=q := by
      apply S.closedEmbedding.2.1
      exact (hEnd (S.inclusion q) (hiU (mem_range_self q))).1.symm.trans (hFix q 0 h0)
    let b : Z→M:=fun z=>(f z).proj
    have hb : ContMDiff IG IE ∞ b:=projection_smooth.comp hf
    have hbU (z : Z) : b z∈U := by
      obtain ⟨q,hq,_⟩:=hmem z
      exact hiU ⟨q,hq.symm⟩
    have hg : ContMDiff IG IF ∞ (r ∘ b):=hr.comp_contMDiff hb hbU
    refine ⟨r ∘ b,hg,?_⟩
    funext z
    obtain ⟨q,hq,_⟩:=hmem z
    change S.inclusion (r (b z))=b z
    change (f z).proj=S.inclusion q at hq
    change S.inclusion (r ((f z).proj))=(f z).proj
    rw [hq,hrS]

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ Z] in
/-- Strong native conormal tautological theorem. For ANY genuine
smooth map f landing in the original conormal subset, f*lambda=0.
No conormal tangent-range equation, factorization, projection lift,
zero tautological pullback or local adapted chart is a premise. -/
theorem conormal_pullback_tautological (S : ClosedSubmanifold F N E M)
    (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    Form.pullback (E := G) f (tautologicalForm (E := E) (M := M))=0 := by
  obtain ⟨g,hg,hbase⟩:=conormal_base_factorization S f hf hmem
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  let b : Z→M:=fun z=>(f z).proj
  let η : StrongDual ℝ E:=(f z).snd
  let Dπ : CotangentModel E→L[ℝ]E:=mfderiv IC IE (fun q : C=>q.proj) (f z)
  let Df : G→L[ℝ]CotangentModel E:=mfderiv IG IC f z
  let DS : F→L[ℝ]E:=mfderiv IF IE S.inclusion (g z)
  let Dg : G→L[ℝ]F:=mfderiv IG IF g z
  have hπ : (mfderiv IG IE b z : G→L[ℝ]E)=Dπ.comp Df:=
    mfderiv_comp z ((projection_smooth (F := E) (N := M)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  have hS : (mfderiv IG IE (S.inclusion ∘ g) z : G→L[ℝ]E)=DS.comp Dg:=
    mfderiv_comp z (S.closedEmbedding.1.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hEqD := congrArg (fun k : Z→M=>(show G→L[ℝ]E from mfderiv IG IE k z)) hbase
  have hD : Dπ.comp Df=DS.comp Dg:=hπ.symm.trans (hEqD.symm.trans hS)
  obtain ⟨q,hq,hann⟩:=hmem z
  have hgq : g z=q:=S.closedEmbedding.2.1 ((congrFun hbase z).trans hq)
  have hη (u : F) : η (DS u)=0 := by
    have h:=hann u
    change η ((show F→L[ℝ]E from mfderiv IF IE S.inclusion q) u)=0 at h
    change η ((show F→L[ℝ]E from mfderiv IF IE S.inclusion (g z)) u)=0
    rw [hgq]
    exact h
  have hv:=congrArg (fun D : G→L[ℝ]E=>η (D (vs 0))) hD
  change η (Dπ (Df (vs 0)))=0
  change η (Dπ (Df (vs 0)))=η (DS (Dg (vs 0))) at hv
  rw [hv,hη]

omit [FiniteDimensional ℝ G] in
/-- Native isotropy of every actual smooth conormal-valued map for
literal canonical -d lambda. This is the isotropy input to Cor3.7,
NOT construction of its still-separate full conormal atlas/dimension. -/
theorem conormal_pullback_canonical (S : ClosedSubmanifold F N E M)
    (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    Form.pullback (E := G) f (canonicalCotangentForm (E := E) (M := M))=0 := by
  funext z
  have h:=Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen f
    isOpen_univ hf.contMDiffOn (tautologicalForm (E := E) (M := M))
    Ch02Cotangent.tautologicalForm_isSmooth z (mem_univ z)
  rw [conormal_pullback_tautological S f hf hmem] at h
  have hz : (0 : Form G Z 1).exteriorDerivative z=0 := by
    apply Ch07OriginalRelativePrimitive.globally_closed_exterior
    intro q y hy
    have h0 : (0 : Form G Z 1).inChart q=(fun _ : G=>(0 : G [⋀^Fin 1]→L[ℝ]ℝ)) := by
      funext v
      apply ContinuousAlternatingMap.ext
      intro vs
      rfl
    rw [h0]
    apply ContinuousAlternatingMap.ext
    intro vs
    simp [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hpb : Form.pullback (E := G) f
      ((tautologicalForm (E := E) (M := M)).exteriorDerivative) z=0:=h.symm.trans hz
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv:=congrArg (fun A : G [⋀^Fin 2]→L[ℝ]ℝ=>A vs) hpb
  change -((tautologicalForm (E := E) (M := M)).exteriorDerivative (f z)
    (fun i=>mfderiv IG IC f z (vs i)))=0
  change (tautologicalForm (E := E) (M := M)).exteriorDerivative (f z)
    (fun i=>mfderiv IG IC f z (vs i))=0 at hv
  rw [hv,neg_zero]

/-- Original Proposition3.6, EXACT archived statement for the literal
conormal subtype with ANY supplied genuine native smooth submanifold
atlas and inclusion, as the book's preceding submanifold setup.
No compactness or Nonempty is required. Construction of the atlas
itself (preceding exercise / Cor3.7) is distinct and NOT claimed. -/
theorem proposition_3_6 (S : ClosedSubmanifold F N E M) :
    tautologicalVanishesOnConormalStatement S := by
  intro charts
  letI : ChartedSpace E ↥(conormalBundleSet S):=charts
  intro hMan
  letI : IsManifold IE ∞ ↥(conormalBundleSet S):=hMan
  intro hEmb
  exact conormal_pullback_tautological S (fun z : ↥(conormalBundleSet S)=>z.1)
    hEmb.1.1 (fun z=>z.property)

#print axioms conormal_base_factorization
#print axioms conormal_pullback_tautological
#print axioms conormal_pullback_canonical
#print axioms proposition_3_6
end CannasHarness.Smooth.Ch03ConormalTautologicalComplete
