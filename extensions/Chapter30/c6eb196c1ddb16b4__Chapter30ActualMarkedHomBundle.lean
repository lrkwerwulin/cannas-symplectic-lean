import CannasHarness.Chapter30ActualLocalMixedExtensionFormula
import CannasHarness.Chapter30ActualMarkedHaarCrossAverage
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Convex.Basic

/-! Real sections of the stock Hom bundle between the two
original marked tangent pullbacks. Use its true paired atlas
for returning a coordinate CLM to the actual fibres and
for evaluating a smooth section. The two original constraints
are convex in each individual actual Hom fibre. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IL" => 𝓘(ℝ,E→L[ℝ]F)

/-- The pullback family is a type synonym of the original tangent
fibres. Expose the same canonical normed structures in those
fibres for Mathlib's genuine continuous-linear Hom bundle. -/
instance actualMarkedPullbackTangent_normed (i : C^∞⟮IZ,Z;IM,M⟯) (x : Z) :
    NormedAddCommGroup (((i : Z→M) *ᵖ (TangentSpace IM)) x) :=
  inferInstanceAs (NormedAddCommGroup E)

instance actualMarkedPullbackTangent_normedSpace (i : C^∞⟮IZ,Z;IM,M⟯) (x : Z) :
    NormedSpace ℝ (((i : Z→M) *ᵖ (TangentSpace IM)) x) :=
  inferInstanceAs (NormedSpace ℝ E)

abbrev ActualMarkedHomFiber (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (z : Z) :=
  (((i₀ : Z→M) *ᵖ (TangentSpace IM)) z →L[ℝ] ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z)

abbrev ActualMarkedHomBundle (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) :=
  Bundle.TotalSpace (E→L[ℝ]F) (ActualMarkedHomFiber i₀ i₁)

def actualMarkedHomSection (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (z : Z) : ActualMarkedHomBundle i₀ i₁ := ⟨z,L z⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]

instance actualMarkedPullbackTangent_fiberBundle (i : C^∞⟮IZ,Z;IM,M⟯) :
    FiberBundle E ((i : Z→M) *ᵖ (TangentSpace IM)) :=
  FiberBundle.pullback (F:=E) (E:=TangentSpace IM) i

instance actualMarkedPullbackTangent_vectorBundle (i : C^∞⟮IZ,Z;IM,M⟯) :
    VectorBundle ℝ E ((i : Z→M) *ᵖ (TangentSpace IM)) :=
  VectorBundle.pullback (𝕜:=ℝ) (F:=E) (E:=TangentSpace IM) i

instance actualMarkedPullbackTangent_contMDiffVectorBundle (i : C^∞⟮IZ,Z;IM,M⟯) :
    ContMDiffVectorBundle ∞ E ((i : Z→M) *ᵖ (TangentSpace IM)) IZ :=
  ContMDiffVectorBundle.pullback E (TangentSpace IM) IZ i

variable [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Transport a given coordinate operator to the actual same-base
native Hom fibre, by forward original source frame and inverse
original target frame. -/
def actualMarkedNativeChartBack
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (C : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) : E→L[ℝ]F :=
  (show F→L[ℝ]F from (actualMarkedAmbientFrame i₁ p₁).symmL ℝ z).comp
    ((C z).comp (show E→L[ℝ]E from (actualMarkedAmbientFrame i₀ p₀).continuousLinearMapAt ℝ z))

/-- Actual native section smoothness via the true Hom inverse
chart, not a stand-in product of a base with a globally fixed
operator space. -/
theorem actual_markedNativeChartBack_hom_contMDiffOn
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (C : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (U : Set Z)
    (hU : U ⊆ (actualMarkedAmbientFrame i₀ p₀).baseSet ∩ (actualMarkedAmbientFrame i₁ p₁).baseSet)
    (hC : ContMDiffOn IZ IL ∞ C U) :
    ContMDiffOn IZ ((IZ).prod IL) ∞
      (actualMarkedHomSection i₀ i₁ (actualMarkedNativeChartBack i₀ i₁ C p₀ p₁)) U := by
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  letI : MemTrivializationAtlas e₀ := actual_markedAmbientFrame_memAtlas i₀ p₀
  letI : MemTrivializationAtlas e₁ := actual_markedAmbientFrame_memAtlas i₁ p₁
  let e : Bundle.Trivialization (E→L[ℝ]F) (Bundle.TotalSpace.proj : ActualMarkedHomBundle i₀ i₁→Z) :=
    e₀.continuousLinearMap (RingHom.id ℝ) e₁
  letI : MemTrivializationAtlas e := Bundle.ContinuousLinearMap.memTrivializationAtlas (RingHom.id ℝ) e₀ e₁
  let g : Z→Z×(E→L[ℝ]F) := fun z ↦ (z,C z)
  have hG : ContMDiffOn IZ ((IZ).prod IL) ∞ g U := contMDiffOn_id.prodMk hC
  have hMap : MapsTo g U e.target := fun z hz ↦ e.mem_target.mpr (hU hz)
  exact e.contMDiffOn_symm.comp hG hMap

/-- Genuine smooth Hom sections act smoothly on the original
marked tangent total space, by true native fibre evaluation. -/
theorem actual_markedHomSection_smooth_evaluation
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F)
    (hL : ContMDiff IZ ((IZ).prod IL) ∞ (actualMarkedHomSection i₀ i₁ L)) :
    ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L) := by
  have hP : ContMDiff ((IZ).prod IM) IZ ∞ (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₀→Z) :=
    Bundle.contMDiff_proj ((i₀ : Z→M) *ᵖ (TangentSpace IM))
  have hA : ContMDiff ((IZ).prod IM) ((IZ).prod IL) ∞
      (fun t : ActualMarkedTangentBundle i₀ ↦ (⟨t.proj,L t.proj⟩ : ActualMarkedHomBundle i₀ i₁)) :=
    hL.comp hP
  have hB : ContMDiff ((IZ).prod IM) ((IZ).prod IM) ∞
      (fun t : ActualMarkedTangentBundle i₀ ↦ (⟨t.proj,t.2⟩ : ActualMarkedTangentBundle i₀)) := contMDiff_id
  exact ContMDiff.clm_bundle_apply hA hB

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Exact affine constraints in one actual Hom fibre. -/
def ActualMarkedCrossPoint
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (z : Z) (L : ActualMarkedHomFiber i₀ i₁ z) : Prop :=
  (∀ w : W, L (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w) ∧
    ∀ (v : E) (w : W),
      Form.eval₂ ω₁.form (i₁ z) (L v) (actualMarkedEmbeddingJet i₁ z w) =
        Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w)

/-- Convexity in the true same-base native Hom fibre. Both
equalities survive scalar weighting with weights summing to one. -/
theorem actual_markedCrossPoint_convex
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (z : Z) : Convex ℝ {L : ActualMarkedHomFiber i₀ i₁ z | ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z L} := by
  apply convex_iff_add_mem.mpr
  intro L hL K hK a b _ _ hab
  change ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z L at hL
  change ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z K at hK
  refine ⟨?_,?_⟩
  · intro w
    change a • L (actualMarkedEmbeddingJet i₀ z w) + b • K (actualMarkedEmbeddingJet i₀ z w) =
      actualMarkedEmbeddingJet i₁ z w
    rw [hL.1,hK.1,← add_smul,hab,one_smul]
  · intro v w
    let T := actualMarkedRightSlot ω₁.form (i₁ z) (actualMarkedEmbeddingJet i₁ z w)
    let c := Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w)
    have hTL : T (L v) = c :=
      (actual_markedRightSlot_apply ω₁.form (i₁ z) (L v) (actualMarkedEmbeddingJet i₁ z w)).trans (hL.2 v w)
    have hTK : T (K v) = c :=
      (actual_markedRightSlot_apply ω₁.form (i₁ z) (K v) (actualMarkedEmbeddingJet i₁ z w)).trans (hK.2 v w)
    calc
      _ = T (a • L v + b • K v) := (actual_markedRightSlot_apply ω₁.form (i₁ z) _ _).symm
      _ = c := by rw [map_add,map_smul,map_smul,hTL,hTK,← add_smul,hab,one_smul]

#print axioms actual_markedNativeChartBack_hom_contMDiffOn
#print axioms actual_markedHomSection_smooth_evaluation
#print axioms actual_markedCrossPoint_convex
end CannasHarness.Smooth.Ch30ActualMarkedBundles
