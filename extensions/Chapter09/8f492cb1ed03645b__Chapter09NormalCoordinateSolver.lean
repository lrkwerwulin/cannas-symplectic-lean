import CannasHarness.Chapter09NormalLinear
import CannasHarness.Chapter13RawTwoFormPairing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch09NormalCoordinateSolver
open CannasHarness.Linear Ch13RawTwoFormPairing
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def pair (G : V →L[ℝ] StrongDual ℝ V) (A : W →L[ℝ] V) : V →L[ℝ] StrongDual ℝ W :=
  ((ContinuousLinearMap.compL ℝ W V ℝ).flip A).comp G

/-- Actual simultaneous metric/symplectic equations, on fixed chart
spaces; its inverse will produce normal representatives smoothly. -/
def block (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V) :
    V →L[ℝ] (StrongDual ℝ W × StrongDual ℝ W) :=
  (pair G A).prod (pair (twoFormFlat w) A)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem block_injective (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V)
    (hg : ∀ v : V, v≠0 → 0<G v v)
    (hLag : CannasHarness.Linear.IsLagrangian (asBilinear w) A.toLinearMap.range) :
    Function.Injective (block G w A) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro v hv
  change v=0
  have h2 (u : W) : asBilinear w v (A u)=0 := by
    have h := congrArg (fun z : StrongDual ℝ W × StrongDual ℝ W => z.2 u) hv
    change twoFormFlat w v (A u)=0 at h
    exact h
  have ho : v∈orthogonal (asBilinear w) A.toLinearMap.range := by
    rintro _ ⟨u,rfl⟩
    exact h2 u
  have hr : v∈A.toLinearMap.range := hLag.symm ▸ ho
  obtain ⟨u,hu⟩ := hr
  have h1 := congrArg (fun z : StrongDual ℝ W × StrongDual ℝ W => z.1 u) hv
  change G v (A u)=0 at h1
  change A u=v at hu
  rw [hu] at h1
  by_contra hn
  exact (hg v hn).ne' h1

theorem block_isInvertible (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V)
    (hg : ∀ v : V, v≠0 → 0<G v v)
    (hLag : CannasHarness.Linear.IsLagrangian (asBilinear w) A.toLinearMap.range)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) :
    (block G w A).IsInvertible := by
  have hd : Module.finrank ℝ (StrongDual ℝ W)=Module.finrank ℝ W := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ W) :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq.symm
      _ = Module.finrank ℝ W := Subspace.dual_finrank_eq
  let e : V ≃L[ℝ] (StrongDual ℝ W × StrongDual ℝ W) :=
    ((block G w A).toLinearMap.linearEquivOfInjective (block_injective G w A hg hLag)
      (by rw [Module.finrank_prod,hd]; omega)).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- This is an actual inverse of the simultaneous equations, not a
chosen solution premise or a supplied smooth family. -/
def lift (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V) :
    StrongDual ℝ W →L[ℝ] V :=
  (block G w A).inverse.comp (ContinuousLinearMap.inr ℝ (StrongDual ℝ W) (StrongDual ℝ W))

theorem lift_pairings (G : V →L[ℝ] StrongDual ℝ V) (w : TwoForm V) (A : W →L[ℝ] V)
    (hg : ∀ v : V, v≠0 → 0<G v v)
    (hLag : CannasHarness.Linear.IsLagrangian (asBilinear w) A.toLinearMap.range)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) (ξ : StrongDual ℝ W) :
    (∀ u : W, G (lift G w A ξ) (A u)=0) ∧
      (∀ u : W, w ![lift G w A ξ,A u]=ξ u) := by
  have h := (block_isInvertible G w A hg hLag hdim).self_apply_inverse (0,ξ)
  change block G w A (lift G w A ξ)=(0,ξ) at h
  constructor
  · intro u
    exact congrArg (fun z : StrongDual ℝ W × StrongDual ℝ W => z.1 u) h
  · intro u
    have hh := congrArg (fun z : StrongDual ℝ W × StrongDual ℝ W => z.2 u) h
    change twoFormFlat w (lift G w A ξ) (A u)=ξ u at hh
    rwa [twoFormFlat_apply] at hh

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem block_contDiffOn {s : Set X} {G : X → V →L[ℝ] StrongDual ℝ V}
    {w : X → TwoForm V} {A : X → W →L[ℝ] V}
    (hG : ContDiffOn ℝ ∞ G s) (hw : ContDiffOn ℝ ∞ w s) (hA : ContDiffOn ℝ ∞ A s) :
    ContDiffOn ℝ ∞ (fun x => block (G x) (w x) (A x)) s := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have h1 : ContDiffOn ℝ ∞ (fun x => pair (G x) (A x) v) s := by
    apply contDiffOn_clm_apply.mpr
    intro u
    exact (hG.clm_apply contDiffOn_const).clm_apply (hA.clm_apply contDiffOn_const)
  have hFlat0 : ContDiff ℝ ∞ (fun z : TwoForm V => twoFormFlat (E := V) z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := TwoForm V)
      (F := V →L[ℝ] StrongDual ℝ V) (n := ∞) (twoFormFlat (E := V))
  have hFlat : ContDiffOn ℝ ∞ (fun x => twoFormFlat (w x)) s :=
    hFlat0.comp_contDiffOn hw
  have h2 : ContDiffOn ℝ ∞ (fun x => pair (twoFormFlat (w x)) (A x) v) s := by
    apply contDiffOn_clm_apply.mpr
    intro u
    exact (hFlat.clm_apply contDiffOn_const).clm_apply (hA.clm_apply contDiffOn_const)
  exact h1.prodMk h2

/-- Invertibility is proved from positivity and the true Lagrangian
tangent range, so inverse-map smoothness gives a genuine C∞ normal lift. -/
theorem lift_contDiffOn {s : Set X} {G : X → V →L[ℝ] StrongDual ℝ V}
    {w : X → TwoForm V} {A : X → W →L[ℝ] V}
    (hG : ContDiffOn ℝ ∞ G s) (hw : ContDiffOn ℝ ∞ w s) (hA : ContDiffOn ℝ ∞ A s)
    (hg : ∀ x∈s, ∀ v : V, v≠0 → 0<G x v v)
    (hLag : ∀ x∈s, CannasHarness.Linear.IsLagrangian (asBilinear (w x)) (A x).toLinearMap.range)
    (hdim : Module.finrank ℝ V=2*Module.finrank ℝ W) :
    ContDiffOn ℝ ∞ (fun x => lift (G x) (w x) (A x)) s := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hB := block_contDiffOn hG hw hA
  have hI : ContDiffOn ℝ ∞ (fun x => (block (G x) (w x) (A x)).inverse) s := by
    intro x hx
    exact ((block_isInvertible (G x) (w x) (A x) (hg x hx) (hLag x hx) hdim).contDiffAt_map_inverse
      (n := ∞)).comp_contDiffWithinAt x (hB x hx)
  exact hI.clm_comp contDiffOn_const

#print axioms block_injective
#print axioms block_isInvertible
#print axioms lift_pairings
#print axioms block_contDiffOn
#print axioms lift_contDiffOn
end CannasHarness.Smooth.Ch09NormalCoordinateSolver
