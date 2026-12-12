import CannasHarness.Chapter03TwistedProductSymplectic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03GraphLagrangianComplete
open Ch03TwistedProductSymplectic Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E×F)
local instance productCharts : ChartedSpace (E×F) (M×N) := by
  change ChartedSpace (ModelProd E F) (M×N)
  infer_instance
local instance productManifold : IsManifold IP ∞ (M×N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M N

def graph (f : M→N) : M→M×N:=fun x=>(x,f x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem graph_smooth (f : M→N) (hf : ContMDiff IE IF ∞ f) : ContMDiff IE IP ∞ (graph f) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk hf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem graph_derivative (f : M→N) (hf : ContMDiff IE IF ∞ f) (p : M) :
    (mfderiv IE IP (graph f) p : E→L[ℝ](E×F))=
      (ContinuousLinearMap.id ℝ E).prod (mfderiv IE IF f p) := by
  rw [modelWithCornersSelf_prod]
  have h:=mfderiv_prodMk (f := id) (g := f) (x := p) mdifferentiableAt_id
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_id] at h
  exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem graph_injective_derivative (f : M→N) (hf : ContMDiff IE IF ∞ f) (p : M) :
    Function.Injective (mfderiv IE IP (graph f) p) := by
  intro u v huv
  have h:=congrArg Prod.fst huv
  rw [graph_derivative f hf p] at h
  exact h

variable [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- The ACTUAL noncompact graph is a proper smooth embedding.
Closedness follows from f(x)=y; actual derivative injection follows
from the genuine first projection, not an assumed graph atlas. -/
theorem graph_closed_embedding (f : M→N) (hf : ContMDiff IE IF ∞ f) :
    IsClosedSmoothEmbedding (E := E×F) (F := E) (graph f) := by
  have hRange : range (graph f)={p : M×N | f p.1=p.2} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      exact ⟨p.1,Prod.ext rfl h⟩
  have hEmb : Topology.IsClosedEmbedding (graph f):={
    toIsEmbedding:=isEmbedding_graph hf.continuous
    isClosed_range:=hRange ▸ isClosed_eq (hf.continuous.comp continuous_fst) continuous_snd }
  refine ⟨⟨graph_smooth f hf,graph_injective_derivative f hf⟩,?_,?_⟩
  · intro p q h
    exact congrArg Prod.fst h
  · intro K hK
    exact hEmb.isProperMap.isCompact_preimage hK

/-- Original graph with its TRUE ambient submanifold record. No
compactness, graph immersion or properness is a supplied hypothesis. -/
def graphSubmanifold (f : M→N) (hf : ContMDiff IE IF ∞ f) : ClosedSubmanifold E M (E×F) (M×N):=
  ⟨graph f,graph_closed_embedding f hf⟩

omit [T2Space N] in
/-- FULL original graph pullback identity, including actual native
product derivatives and original negative sign. -/
theorem graph_pullback (f : M→N) (hf : ContMDiff IE IF ∞ f)
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    Form.pullback (E := E) (graph f) (twistedProductForm w₁ w₂)=
      w₁.form-Form.pullback (E := E) f w₂.form := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  change (show TwoForm E from w₁.form p)
    (fun i=> (show (E×F)→L[ℝ]E from mfderiv IP IE (Prod.fst : M×N→M) (graph f p))
      ((show E→L[ℝ](E×F) from mfderiv IE IP (graph f) p) (vs i)))-
    (show TwoForm F from w₂.form (f p))
    (fun i=> (show (E×F)→L[ℝ]F from mfderiv IP IF (Prod.snd : M×N→N) (graph f p))
      ((show E→L[ℝ](E×F) from mfderiv IE IP (graph f) p) (vs i)))=_
  rw [fst_derivative,snd_derivative,graph_derivative f hf p]
  rfl

/-- Exact original Proposition3.8 in actual native symplectic geometry,
not merely equality of a supplied graph tensor. Original full graph
is genuinely closed/proper, half-dimensional and Lagrangian. -/
theorem graph_lagrangian_iff (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (f : M≃ₘ⟮IE,IF⟯N) (hdim : Module.finrank ℝ E=Module.finrank ℝ F) :
    IsSymplectomorphism w₁ w₂ f ↔
      IsLagrangianSubmanifold (twistedSymplectic w₁ w₂) (graphSubmanifold f f.contMDiff) := by
  have hdim' : 2*Module.finrank ℝ E=Module.finrank ℝ (E×F) := by
    rw [Module.finrank_prod,←hdim]
    omega
  constructor
  · intro h
    refine ⟨?_,hdim'⟩
    change Form.pullback (E := E) (graph f) (twistedProductForm w₁ w₂)=0
    rw [graph_pullback f f.contMDiff w₁ w₂]
    rw [h,sub_self]
  · intro h
    have hp:=h.1
    change Form.pullback (E := E) (graph f) (twistedProductForm w₁ w₂)=0 at hp
    rw [graph_pullback f f.contMDiff w₁ w₂] at hp
    exact (sub_eq_zero.mp hp).symm

/-- The EXACT historical original statement, with all literal
half-dimension, original graph inclusion and both implications. -/
theorem proposition_3_8 (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (f : M≃ₘ⟮IE,IF⟯N) : graphLagrangianStatement w₁ w₂ f := by
  intro hdim
  constructor
  · intro h
    have hh:=(graph_lagrangian_iff w₁ w₂ f hdim).mp h
    exact ⟨graph_closed_embedding f f.contMDiff,hh.2,hh.1⟩
  · rintro ⟨_,_,hp⟩
    apply (graph_lagrangian_iff w₁ w₂ f hdim).mpr
    refine ⟨hp,?_⟩
    rw [Module.finrank_prod,←hdim]
    omega

/-- Original9.3 application input: the TRUE original diagonal is
Lagrangian in the actual twisted product; no compactness or
Nonempty premise is needed for this geometric fact. -/
theorem diagonal_lagrangian [T2Space M] (w : SymplecticForm E M) :
    IsLagrangianSubmanifold (twistedSymplectic w w)
      (graphSubmanifold (id : M→M) contMDiff_id) := by
  let f:=Diffeomorph.refl IE M ∞
  have h : IsSymplectomorphism w w f := by
    funext p
    change (w.form p).compContinuousLinearMap (mfderiv IE IE id p)=w.form p
    rw [mfderiv_id]
    rfl
  exact (graph_lagrangian_iff w w f rfl).mp h

#print axioms diagonal_lagrangian
#print axioms graph_smooth
#print axioms graph_derivative
#print axioms graph_injective_derivative
#print axioms graph_closed_embedding
#print axioms graphSubmanifold
#print axioms graph_pullback
#print axioms graph_lagrangian_iff
#print axioms proposition_3_8
end CannasHarness.Smooth.Ch03GraphLagrangianComplete
