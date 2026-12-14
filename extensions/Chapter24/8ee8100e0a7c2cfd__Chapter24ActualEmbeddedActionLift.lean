import CannasHarness.Chapter24ActualFirstWindowMomentLevel
import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction
import Mathlib.Topology.Maps.Proper.Basic

/-! Genuine actions induced on an embedded native manifold, using an
actual ambient smooth lift rather than assuming smoothness of the
induced action. Compact parameters make the actual action graph proper. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualEmbeddedAction

section NativeLift
variable {D G E M F L : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace L] [ChartedSpace F L] [IsManifold 𝓘(ℝ,F) ∞ L]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "ILP" => ModelWithCorners.prod ID IF
local notation "IMP" => ModelWithCorners.prod ID IE

/-- A literal carrier map whose ambient composite is the true smooth
action determines the native smooth action on the existing atlas. -/
def actual_embeddedSmoothActionLift (j : L → M) (hj : ContMDiff IF IE ∞ j)
    (he : IsEmbedding j)
    (hd : ∀ p : L, Injective (show F →L[ℝ] E from mfderiv IF IE j p))
    (ψ : SmoothAction D G E M) (a : G → L → L)
    (hA : ∀ g p, j (a g p) = ψ.action g (j p)) : SmoothAction D G F L := by
  let f : G × L → L := fun p ↦ a p.1 p.2
  let J : G × L → G × M := fun p ↦ (p.1,j p.2)
  have hJ : ContMDiff ILP IMP ∞ J :=
    contMDiff_fst.prodMk (hj.comp contMDiff_snd)
  have heq : j ∘ f = (fun q : G × M ↦ ψ.action q.1 q.2) ∘ J :=
    funext fun p ↦ hA p.1 p.2
  have hs : ContMDiff ILP IE ∞ (j ∘ f) := by
    rw [heq]
    exact ψ.smooth.comp hJ
  have hrange : range (j ∘ f) ⊆ range j := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  have hfSmooth : ContMDiff ILP IF ∞ f := by
    letI : ChartedSpace (D × F) (G × L) := by
      change ChartedSpace (ModelProd D F) (G × L)
      infer_instance
    have hs' : ContMDiff 𝓘(ℝ,D × F) IE ∞ (j ∘ f) := by
      simpa only [modelWithCornersSelf_prod] using hs
    obtain ⟨k,hk,heK⟩ :=
      Ch30NativeChern.book_native_embedded_corestriction j hj hd he (j ∘ f) hs' hrange
    have hk' : ContMDiff ILP IF ∞ k := by
      simpa only [modelWithCornersSelf_prod] using hk
    have hf : f = k := funext fun p ↦ he.injective (heK p).symm
    exact hf.symm ▸ hk'
  refine ⟨a,?_,?_,hfSmooth⟩
  · intro p
    exact he.injective ((hA 1 p).trans (ψ.one (j p)))
  · intro g h p
    apply he.injective
    rw [hA,hA,hA,ψ.mul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold IE ∞ M] [IsManifold IF ∞ L] in
/-- Base-tangent naturality is the actual chain rule for the two
factorizations, not part of the data of the lifted action. -/
theorem actual_embeddedAction_fixed_tangent
    (i : L → M) (hi : ContMDiff IF IE ∞ i)
    (a : SmoothAction D G F L) (ψ : SmoothAction D G E M)
    (he : ∀ g p, i (a.action g p) = ψ.action g (i p))
    (g : G) (p : L) (v : F) :
    (mfderiv IF IE i (a.action g p)) (mfderiv IF IF (a.action g) p v) =
      (mfderiv IE IE (ψ.action g) (i p)) (mfderiv IF IE i p v) := by
  have ha : ContMDiff IF IF ∞ (a.action g) :=
    a.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hψ : ContMDiff IE IE ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have d₁ := mfderiv_comp (I := IF) (I' := IF) (I'' := IE) p
    (hi.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  have d₂ := mfderiv_comp (I := IF) (I' := IE) (I'' := IE) p
    (hψ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [show i ∘ a.action g = ψ.action g ∘ i from funext (he g)] at d₁
  exact DFunLike.congr_fun (d₁.symm.trans d₂) v
end NativeLift

section Compact
variable {H X : Type} [TopologicalSpace H] [CompactSpace H]
  [TopologicalSpace X] [T2Space X]

/-- Properness of the actual action graph for any compact parameter
space, without compactness of the acted-on space or an abstract
properness assumption. -/
theorem compact_parameter_actionGraph_proper (a : H × X → X) (ha : Continuous a) :
    IsProperMap (fun p : H × X ↦ (a p,p.2)) := by
  let q : H × X → X × X := fun p ↦ (a p,p.2)
  have hq : Continuous q := ha.prodMk continuous_snd
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hq,?_,?_⟩
  · intro S hS
    let f : H × (X × X) → H × X := fun p ↦ (p.1,p.2.2)
    have hf : Continuous f := continuous_fst.prodMk continuous_snd.snd
    let V : Set (H × (X × X)) := {p | f p ∈ S ∧ a (f p) = p.2.1}
    have hV : IsClosed V :=
      (hS.preimage hf).inter (isClosed_eq (ha.comp hf) continuous_snd.fst)
    have h : q '' S = Prod.snd '' V := by
      ext y
      constructor
      · rintro ⟨⟨g,x⟩,hx,rfl⟩
        exact ⟨(g,(a (g,x),x)),⟨hx,rfl⟩,rfl⟩
      · rintro ⟨⟨g,y⟩,⟨hy,he⟩,rfl⟩
        exact ⟨(g,y.2),hy,Prod.ext he rfl⟩
    rw [h]
    exact isClosedMap_snd_of_compactSpace _ hV
  · intro y
    apply ((isCompact_univ (X := H)).prod (isCompact_singleton (x := y.2))).of_isClosed_subset
      (isClosed_singleton.preimage hq)
    intro p hp
    change q p = y at hp
    exact ⟨trivial, congrArg Prod.snd hp⟩
end Compact

#print axioms actual_embeddedSmoothActionLift
#print axioms actual_embeddedAction_fixed_tangent
#print axioms compact_parameter_actionGraph_proper
end CannasHarness.Smooth.Ch24ActualEmbeddedAction
