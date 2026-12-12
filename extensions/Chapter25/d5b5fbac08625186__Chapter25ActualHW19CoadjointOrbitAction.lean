import CannasHarness.Chapter22ActualHW17CoadjointOrbitPointwiseKks
import CannasHarness.CodexAIGCMomentMaps

/-! The genuine homogeneous orbit action, smooth on the accepted
native homogeneous-space atlas, not an action on an assumed embedded
ambient subset. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Set Function Filter IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]
local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) I ξ
local notation "R[" ξ "]" => OrbitHorzAt I ξ (1 : G)
local notation "J[" ξ "]" => 𝓘(ℝ,R[ξ])
local notation "Jᴰ" => 𝓘(ℝ,D)
local notation "𝔤" => GroupLieAlgebra I G

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Literal left multiplication on the genuine coadjoint cosets. -/
def actualBookCoadjointOrbitAct (ξ : D) (a : G) : Q[ξ] → Q[ξ] :=
  Quotient.lift (fun g : G => nativeOrbitProjection I ξ (a*g))
    (fun g h rel => by
      apply nativeOrbitValue_injective (G := G) I ξ
      have h0 : actualCoadjoint I g ξ = actualCoadjoint I h ξ :=
        congrArg (nativeOrbitValue (G := G) I ξ) (Quotient.sound rel)
      rw [nativeOrbitValue_projection,nativeOrbitValue_projection,
        actualCoadjoint_mul,actualCoadjoint_mul,h0])

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
@[simp] theorem actualBookCoadjointOrbitAct_projection (ξ : D) (a g : G) :
    actualBookCoadjointOrbitAct I ξ a (nativeOrbitProjection I ξ g) =
      nativeOrbitProjection I ξ (a*g) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookCoadjointOrbitAct_one (ξ : D) (q : Q[ξ]) :
    actualBookCoadjointOrbitAct I ξ (1 : G) q = q := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  rw [actualBookCoadjointOrbitAct_projection,one_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookCoadjointOrbitAct_mul (ξ : D) (a b : G) (q : Q[ξ]) :
    actualBookCoadjointOrbitAct I ξ (a*b) q =
      actualBookCoadjointOrbitAct I ξ a (actualBookCoadjointOrbitAct I ξ b q) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  simp only [actualBookCoadjointOrbitAct_projection,mul_assoc]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The inclusion really intertwines the orbit action with the native
coadjoint action on the whole dual. -/
theorem actualBookCoadjointOrbitAct_value (ξ : D) (a : G) (q : Q[ξ]) :
    nativeOrbitValue I ξ (actualBookCoadjointOrbitAct I ξ a q) =
      actualCoadjoint I a (nativeOrbitValue I ξ q) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  simp only [actualBookCoadjointOrbitAct_projection,nativeOrbitValue_projection,actualCoadjoint_mul]

/-- Joint smoothness on the entire native homogeneous orbit, from
actual smooth local sections of its quotient projection. -/
theorem actualBookCoadjointOrbitAct_smooth (ξ : D) :
    ContMDiff (I.prod J[ξ]) J[ξ] ∞
      (fun x : G × Q[ξ] => actualBookCoadjointOrbitAct I ξ x.1 x.2) := by
  intro x
  obtain ⟨a,q⟩ := x
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  let p := nativeOrbitProjection (G := G) I ξ
  let P := actualBaseOrbitSection (G := G) I ξ
  let e := nativeTranslatedOrbitChart I ξ g
  let s : Q[ξ] → G := fun y => g * P.sectionFun (e y)
  have hx : p g ∈ e.source := nativeTranslatedOrbitChart_base I ξ g
  have hr : e (p g) ∈ P.V := e.map_source hx
  have he : ContMDiffAt J[ξ] J[ξ] ∞ e (p g) :=
    contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas ⟨g,rfl⟩) hx
  have hs0 : ContMDiffAt J[ξ] I ∞ P.sectionFun (e (p g)) :=
    (P.sectionSmooth _ hr).contMDiffAt (P.openV.mem_nhds hr)
  have hs : ContMDiffAt J[ξ] I ∞ s (p g) :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.comp (p g) (hs0.comp (p g) he)
  have hf : ContMDiffAt (I.prod J[ξ]) I ∞ (@Prod.fst G Q[ξ]) (a,p g) :=
    contMDiffAt_fst
  have hg : ContMDiffAt (I.prod J[ξ]) J[ξ] ∞ (@Prod.snd G Q[ξ]) (a,p g) :=
    contMDiffAt_snd
  have hs' : ContMDiffAt (I.prod J[ξ]) I ∞ (s ∘ Prod.snd) (a,p g) :=
    ContMDiffAt.comp (a,p g) hs hg
  have hmul : ContMDiffAt (I.prod J[ξ]) I ∞
      (fun y : G × Q[ξ] => y.1 * s y.2) (a,p g) := hf.mul hs'
  apply ((actualNativeOrbitProjection_smooth I ξ).contMDiffAt.comp (a,p g) hmul).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
  have hq : p (s y.2) = y.2 := e.left_inv hy
  change actualBookCoadjointOrbitAct I ξ y.1 y.2 = p (y.1 * s y.2)
  calc
    _ = actualBookCoadjointOrbitAct I ξ y.1 (p (s y.2)) :=
      (congrArg (actualBookCoadjointOrbitAct I ξ y.1) hq).symm
    _ = _ := actualBookCoadjointOrbitAct_projection I ξ y.1 (s y.2)

/-- The original fundamental field on the whole true quotient. -/
def actualBookCoadjointOrbitGenerator (ξ : D) (q : Q[ξ]) : E →L[ℝ] R[ξ] :=
  mfderiv I J[ξ] (fun a : G => actualBookCoadjointOrbitAct I ξ a q) (1 : G)

theorem actualBookCoadjointOrbitGenerator_projection (ξ : D) (g : G) :
    actualBookCoadjointOrbitGenerator I ξ (nativeOrbitProjection I ξ g) =
      actualNativeOrbitRightGenerator I ξ g := by
  rfl

theorem actualBookCoadjointOrbitGenerator_surjective (ξ : D) (q : Q[ξ]) :
    Function.Surjective (actualBookCoadjointOrbitGenerator I ξ q) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  rw [actualBookCoadjointOrbitGenerator_projection]
  exact actualNativeOrbitRightGenerator_surjective I ξ g

#print axioms actualBookCoadjointOrbitAct
#print axioms actualBookCoadjointOrbitAct_value
#print axioms actualBookCoadjointOrbitAct_smooth
#print axioms actualBookCoadjointOrbitGenerator_projection
#print axioms actualBookCoadjointOrbitGenerator_surjective
end CannasHarness.Smooth.Ch22HW17.NativeGroup
