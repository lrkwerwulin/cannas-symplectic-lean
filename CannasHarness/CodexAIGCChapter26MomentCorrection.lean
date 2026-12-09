import CannasHarness.CodexAIGCChapter26MomentDefect
import CannasHarness.CodexAIGCChapter26ComomentConverse

/-! §26.3 PDF174:b002–003: the corrected global comoment, without any
connectedness assumption on the symplectic manifold. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Filter Set
namespace CannasHarness.Smooth.Ch26MomentExistence

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A" => C^∞⟮IE,M; IR,ℝ⟯
local notation "br" => lieBracketAtUnit (D := D) (G := G)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem corrections_locallyConstant_of_perfect
    (h₁ : LieH1Vanishes (D := D) (G := G))
    (β : M → Module.Dual ℝ D)
    (hbr : ∀ X Y : D, IsLocallyConstant (fun p => β p (br X Y))) (X : D) :
    IsLocallyConstant (fun p => β p X) := by
  let S : Submodule ℝ D :=
    { carrier := {X | IsLocallyConstant (fun p => β p X)}
      zero_mem' := by
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro p
        exact Eventually.of_forall (fun q => by simp)
      add_mem' := by
        intro X Y hx hy
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro p
        filter_upwards [hx.eventually_eq p, hy.eventually_eq p] with q hq₁ hq₂
        change β q (X+Y) = β p (X+Y)
        rw [map_add, map_add, hq₁,hq₂]
      smul_mem' := by
        intro r X hx
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro p
        filter_upwards [hx.eventually_eq p] with q hq
        change β q (r • X) = β p (r • X)
        rw [map_smul,map_smul,hq] }
  have hp : Submodule.span ℝ (Set.range fun xy : D × D => br xy.1 xy.2) = ⊤ :=
    Ch26CEH1.lieH1Vanishes_iff_perfect.mp h₁
  have hs : Submodule.span ℝ (Set.range fun xy : D × D => br xy.1 xy.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨Y,Z⟩,rfl⟩
    exact hbr Y Z
  rw [hp] at hs
  exact hs (show X ∈ (⊤ : Submodule ℝ D) by simp)

/-- Correct the genuine linear lift by its H² primitive at each point.
Perfectness makes every scalar correction locally constant, including
across arbitrary disconnected bases component by component. -/
theorem exists_corrected_comomentLift (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (h₁ : LieH1Vanishes (D := D) (G := G)) (h₂ : LieH2Vanishes (D := D) (G := G))
    (τ : D →ₗ[ℝ] A) (hτ : ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p) :
    ∃ L : D →ₗ[ℝ] (M → ℝ), Ch26Comoment.IsComomentLift ψ w L := by
  classical
  choose β hβ using fun p => liftedPoissonDefectAt_is_coboundary ψ w τ hτ h₂ p
  let B : D →ₗ[ℝ] (M → ℝ) := {
    toFun X p := β p X
    map_add' X Y := funext fun p => (β p).map_add X Y
    map_smul' r X := funext fun p => (β p).map_smul r X }
  let T : D →ₗ[ℝ] (M → ℝ) := {
    toFun X := τ X
    map_add' X Y := funext fun p => congrArg (fun f : A => f p) (τ.map_add X Y)
    map_smul' r X := funext fun p => congrArg (fun f : A => f p) (τ.map_smul r X) }
  let L := T + B
  have hloc (X : D) : IsLocallyConstant (B X) := by
    apply corrections_locallyConstant_of_perfect h₁ β
    intro Y Z
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    filter_upwards [(liftedPoissonDefect_locallyConstant ψ w τ hτ Y Z).eventually_eq p] with q hq
    rw [hβ q Y Z,hβ p Y Z] at hq
    exact neg_injective hq
  have hd (X : D) (p : M) :
      (show E →L[ℝ] ℝ from mfderiv IE IR (L X) p) = mfderiv IE IR (τ X) p := by
    have hlocal : L X =ᶠ[𝓝 p] fun q => τ X q + B X p := by
      filter_upwards [(hloc X).eventually_eq p] with q hq
      change τ X q + B X q = τ X q + B X p
      rw [hq]
    have h := hlocal.mfderiv_eq (I := IE) (I' := IR)
    let c : M → ℝ := fun _ => B X p
    change (show E →L[ℝ] ℝ from mfderiv IE IR (L X) p) =
      mfderiv IE IR ((τ X : M → ℝ) + c) p at h
    rw [mfderiv_add ((τ X).contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const] at h
    exact h.trans (add_zero (show E →L[ℝ] ℝ from mfderiv IE IR (τ X) p))
  have hv (X : D) (p : M) :
      hamiltonianVector w (L X) p = hamiltonianVector w (τ X) p := by
    apply congrArg (fun d : E →L[ℝ] ℝ => (contractionEquiv w p).symm
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) d))
    exact hd X p
  refine ⟨L, ⟨fun X p => ?_, fun X p => (hv X p).trans (hτ X p), ?_⟩⟩
  · have hB : ContMDiffAt IE IR ∞ (B X) p :=
      contMDiffAt_const.congr_of_eventuallyEq ((hloc X).eventually_eq p)
    exact ((τ X).contMDiff p).add hB
  · intro X Y
    funext p
    unfold poissonBracket
    rw [hv X p, hv Y p]
    have hp := hβ p X Y
    change τ (br X Y) p + β p (br X Y) = poissonBracket w (τ X) (τ Y) p
    linarith

/-- The exact already indexed Theorem 26.2: H¹ and H² vanishing gives a genuine
equivariant moment map for any actual symplectic action of the connected group. -/
theorem momentMapExistenceStatement_verified [ConnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) :
    momentMapExistenceStatement ψ w := by
  intro h₁ h₂ hψ
  obtain ⟨τ,hτ⟩ := exists_smoothFundamentalLinearLift_of_H1 ψ w hψ h₁
  exact (Ch26Comoment.comomentLiftIffHamiltonian ψ w hψ).mpr
    (exists_corrected_comomentLift ψ w h₁ h₂ τ hτ)

#print axioms exists_corrected_comomentLift
#print axioms momentMapExistenceStatement_verified
end CannasHarness.Smooth.Ch26MomentExistence
