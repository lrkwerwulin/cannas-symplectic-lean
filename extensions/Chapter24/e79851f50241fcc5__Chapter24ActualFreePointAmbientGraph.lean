import CannasHarness.Chapter24ActualFreeOrbitGenerator
import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction

/-! Uniform exclusion of near-identity stabilizers near an actual
free point, using the genuine ambient action graph and its local inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFreePointGraph

open Ch24ActualFreeOrbit Ch30NativeChern

variable {D G E M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (p : M)

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod ID IE
local notation "IQ" => ModelWithCorners.prod IE IE

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup ID ∞ G]
  [IsManifold IE ∞ M] in
/-- The actual action graph, which retains its original base point. -/
def ambientActionGraph (z : G × M) : M × M := (ψ.action z.1 z.2,z.2)

local notation "F" => ambientActionGraph ψ

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup ID ∞ G]
  [IsManifold IE ∞ M] in
theorem ambientActionGraph_smooth : ContMDiff IP IQ ∞ F :=
  ψ.smooth.prodMk contMDiff_snd

/-- The actual action graph's derivative is injective at the identity
over a free point. Its second component recovers the ambient tangent,
and its first component on the vertical axis is the native generator. -/
theorem actual_actionGraph_derivative_injective
    (hf : ∀ g : G, ψ.action g p = p → g = 1) :
    Injective (show (D × E) →L[ℝ] (E × E) from mfderiv IP IQ F (1,p)) := by
  let h : G × M → M := fun z ↦ ψ.action z.1 z.2
  let A : (D × E) →L[ℝ] E := mfderiv IP IE h (1,p)
  let B : (D × E) →L[ℝ] (E × E) := mfderiv IP IQ F (1,p)
  have hh : ContMDiff IP IE ∞ h := ψ.smooth
  have hF : B = A.prod (ContinuousLinearMap.snd ℝ D E) := by
    have hb := mfderiv_prodMk (x := ((1 : G),p))
      (hh.mdifferentiableAt (by simp))
      (mdifferentiableAt_snd (I := ID) (I' := IE))
    rw [mfderiv_snd] at hb
    exact hb
  let j : G → G × M := fun g ↦ (g,p)
  have hj : ContMDiff ID IP ∞ j := contMDiff_id.prodMk contMDiff_const
  have hc := mfderiv_comp (I := ID) (I' := IP) (I'' := IE) (1 : G)
    (hh.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hd : mfderiv ID IP j 1 = ContinuousLinearMap.inl ℝ D E := mfderiv_prod_left
  rw [hd] at hc
  have hAxis (v : D) : ψ.fundamental v p = A (v,0) := DFunLike.congr_fun hc v
  change Injective B
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro u hu
  have hz : B u = 0 := hu
  rw [hF] at hz
  have h1 : A u = 0 := congrArg (Prod.fst : E × E → E) hz
  have h2 : u.2 = 0 := congrArg (Prod.snd : E × E → E) hz
  have hU : u = (u.1,0) := Prod.ext rfl h2
  have hAu : A (u.1,0) = 0 := (congrArg A hU).symm.trans h1
  have hA0 : A ((0 : D),0) = 0 := A.map_zero
  have hfirst : u.1 = 0 := actualFreeOrbitGenerator_injective ψ p hf
    ((hAxis u.1).trans (hAu.trans ((hAxis 0).trans hA0).symm))
  rw [Submodule.mem_bot]
  exact Prod.ext hfirst h2

/-- On a product of genuine open sets, the same original action has
no nonidentity stabilizer near the true unit. The neighborhood is
uniform in the ambient point, not just a fixed-point orbit chart. -/
theorem actual_nearIdentity_stabilizers_trivial
    (hf : ∀ g : G, ψ.action g p = p → g = 1) :
    ∃ (V : Set G) (U : Set M), IsOpen V ∧ (1 : G) ∈ V ∧ IsOpen U ∧ p ∈ U ∧
      ∀ g ∈ V, ∀ x ∈ U, ψ.action g x = x → g = 1 := by
  letI : ChartedSpace (D × E) (G × M) := by
    change ChartedSpace (ModelProd D E) (G × M)
    infer_instance
  letI : ChartedSpace (E × E) (M × M) := by
    change ChartedSpace (ModelProd E E) (M × M)
    infer_instance
  letI : IsManifold 𝓘(ℝ,D × E) ∞ (G × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := ID) (I' := IE) G M
  letI : IsManifold 𝓘(ℝ,E × E) ∞ (M × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := IE) (I' := IE) M M
  have hs : ContMDiff 𝓘(ℝ,D × E) 𝓘(ℝ,E × E) ∞ F := by
    simpa only [modelWithCornersSelf_prod] using ambientActionGraph_smooth ψ
  have hd : Injective (show (D × E) →L[ℝ] (E × E) from
      mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,E × E) F (1,p)) := by
    let Φ (I : ModelWithCorners ℝ (D × E) (D × E)) (J : ModelWithCorners ℝ (E × E) (E × E)) :
        (D × E) →L[ℝ] (E × E) := mfderiv I J F (1,p)
    have hEq : Φ 𝓘(ℝ,D × E) 𝓘(ℝ,E × E) = Φ IP IQ :=
      congrArg₂ Φ modelWithCornersSelf_prod modelWithCornersSelf_prod
    change Injective (Φ 𝓘(ℝ,D × E) 𝓘(ℝ,E × E))
    rw [hEq]
    exact actual_actionGraph_derivative_injective ψ p hf
  obtain ⟨r,_,_,hr⟩ := book_native_immersion_ambient_smooth_left_germ F hs ((1 : G),p) hd
  obtain ⟨V,U,hV,hV₁,hU,hUp,hW⟩ := mem_nhds_prod_iff'.mp hr
  refine ⟨V,U,hV,hV₁,hU,hUp,?_⟩
  intro g hg x hx he
  have h₁ : r (F (1,x)) = (1,x) := hW ⟨hV₁,hx⟩
  have hg₁ : r (F (g,x)) = (g,x) := hW ⟨hg,hx⟩
  have hEq : F (g,x) = F (1,x) := Prod.ext (he.trans (ψ.one x).symm) rfl
  exact congrArg Prod.fst (hg₁.symm.trans ((congrArg r hEq).trans h₁))

#print axioms ambientActionGraph_smooth
#print axioms actual_actionGraph_derivative_injective
#print axioms actual_nearIdentity_stabilizers_trivial
end CannasHarness.Smooth.Ch24ActualFreePointGraph
