import CannasHarness.Chapter08NativeSymplecticPullback
import CannasHarness.CodexAIGCLagrangian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03TwistedProductSymplectic
open Ch08NativeSymplecticPullback Ch07OriginalRelativePrimitive Ch13RawTwoFormPairing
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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem fst_smooth : ContMDiff IP IE ∞ (Prod.fst : M×N→M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem snd_smooth : ContMDiff IP IF ∞ (Prod.snd : M×N→N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem fst_derivative (p : M×N) :
    (mfderiv IP IE (Prod.fst : M×N→M) p : (E×F)→L[ℝ]E)=ContinuousLinearMap.fst ℝ E F := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem snd_derivative (p : M×N) :
    (mfderiv IP IF (Prod.snd : M×N→N) p : (E×F)→L[ℝ]F)=ContinuousLinearMap.snd ℝ E F := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

/-- Literal original twisted product form, on arbitrary ambient
native tangent pairs, not just graph tangent vectors. -/
theorem twisted_eval (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (p : M×N) (u v : E×F) :
    Form.eval₂ (twistedProductForm w₁ w₂) p u v=
      Form.eval₂ w₁.form p.1 u.1 v.1-Form.eval₂ w₂.form p.2 u.2 v.2 := by
  change (show TwoForm E from w₁.form p.1)
    (fun i : Fin 2=>(show (E×F)→L[ℝ]E from mfderiv IP IE (Prod.fst : M×N→M) p) (![u,v] i))-
    (show TwoForm F from w₂.form p.2)
    (fun i : Fin 2=>(show (E×F)→L[ℝ]F from mfderiv IP IF (Prod.snd : M×N→N) p) (![u,v] i))=_
  rw [fst_derivative,snd_derivative]
  have hf : (fun i : Fin 2=>ContinuousLinearMap.fst ℝ E F (![u,v] i))=![u.1,v.1] := by
    funext i;fin_cases i <;> rfl
  have hs : (fun i : Fin 2=>ContinuousLinearMap.snd ℝ E F (![u,v] i))=![u.2,v.2] := by
    funext i;fin_cases i <;> rfl
  rw [hf,hs]
  rfl

theorem twisted_smooth (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    (twistedProductForm w₁ w₂).IsSmooth :=
  difference_smooth _ _ (pullback_smooth _ snd_smooth w₂.form w₂.isSymplectic.1)
    (pullback_smooth _ fst_smooth w₁.form w₁.isSymplectic.1)

theorem twisted_closed (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    (twistedProductForm w₁ w₂).IsClosed :=
  difference_closed _ _ (pullback_smooth _ snd_smooth w₂.form w₂.isSymplectic.1)
    (pullback_smooth _ fst_smooth w₁.form w₁.isSymplectic.1)
    (pullback_closed _ snd_smooth w₂.form w₂.isSymplectic.1 w₂.isSymplectic.2.1)
    (pullback_closed _ fst_smooth w₁.form w₁.isSymplectic.1 w₁.isSymplectic.2.1)

/-- Genuine native nondegeneracy of original pr1*omega1-pr2*omega2,
proved by actual independent tangent factors with the negative sign. -/
theorem twisted_nondegenerate (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    (twistedProductForm w₁ w₂).IsNondegenerate := by
  intro p
  change ∀ u : E×F,(∀ v : E×F,Form.eval₂ (twistedProductForm w₁ w₂) p u v=0)→u=0
  intro u hu
  have hz₁ (v : E) : Form.eval₂ w₁.form p.1 u.1 v=0 := by
    have h:=hu (v,0)
    change Form.eval₂ (twistedProductForm w₁ w₂) p u (v,0)=0 at h
    rw [twisted_eval] at h
    have hz : Form.eval₂ w₂.form p.2 u.2 0=0 := by
      change (show TwoForm F from w₂.form p.2) ![u.2,0]=0
      rw [←twoFormFlat_apply]
      exact map_zero _
    rw [hz,sub_zero] at h
    exact h
  have hz₂ (v : F) : Form.eval₂ w₂.form p.2 u.2 v=0 := by
    have h:=hu (0,v)
    change Form.eval₂ (twistedProductForm w₁ w₂) p u (0,v)=0 at h
    rw [twisted_eval] at h
    have hz : Form.eval₂ w₁.form p.1 u.1 0=0 := by
      change (show TwoForm E from w₁.form p.1) ![u.1,0]=0
      rw [←twoFormFlat_apply]
      exact map_zero _
    rw [hz,zero_sub] at h
    exact neg_eq_zero.mp h
  exact Prod.ext (w₁.isSymplectic.2.2 p.1 u.1 hz₁) (w₂.isSymplectic.2.2 p.2 u.2 hz₂)

/-- The actual original twisted product symplectic manifold. -/
def twistedSymplectic (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    SymplecticForm (E×F) (M×N):=
  ⟨twistedProductForm w₁ w₂,twisted_smooth w₁ w₂,twisted_closed w₁ w₂,twisted_nondegenerate w₁ w₂⟩

#print axioms fst_smooth
#print axioms snd_smooth
#print axioms fst_derivative
#print axioms snd_derivative
#print axioms twisted_eval
#print axioms twisted_smooth
#print axioms twisted_closed
#print axioms twisted_nondegenerate
#print axioms twistedSymplectic
end CannasHarness.Smooth.Ch03TwistedProductSymplectic
