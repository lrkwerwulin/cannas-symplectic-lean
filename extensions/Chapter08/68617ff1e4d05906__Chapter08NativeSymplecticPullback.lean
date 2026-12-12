import CannasHarness.Chapter06LocalFormTransport
import CannasHarness.Chapter07OriginalRelativePrimitive
import CannasHarness.Chapter09OpenAmbientDerivative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeSymplecticPullback
open Ch06LocalFormTransport Ch16LocalExteriorCalculus Ch07OriginalRelativePrimitive
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem model_pullback_comp_at (f : E→M) (g : M→N) (A : Form F N k) (y : E)
    (hf : MDifferentiableAt IE IE f y) (hg : MDifferentiableAt IE IF g (f y)) :
    Form.pullback (E := E) f (Form.pullback (E := E) g A) y=
      Form.pullback (E := E) (g ∘ f) A y := by
  unfold Form.pullback
  rw [mfderiv_comp y hg hf]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- Genuine global native smoothness of actual tensor pullback,
obtained by point-local chart composition and the proved model lemma. -/
theorem pullback_smooth (f : M→N) (hf : ContMDiff IE IF ∞ f)
    (A : Form F N k) (hA : A.IsSmooth) : (Form.pullback (E := E) f A).IsSmooth := by
  intro p
  let c:=chartAt E p
  have hci : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcomp : ContMDiffOn IE IF ∞ (f ∘ c.symm) c.target :=
    hf.comp_contMDiffOn hci
  have hAlocal : Form.IsSmoothOn A (univ : Set N) := by
    intro q
    exact (hA q).mono inter_subset_left
  have hS := model_pullback_smoothOn (f ∘ c.symm) c.open_target hcomp A isOpen_univ hAlocal
    (fun _ _=>mem_univ _)
  apply hS.congr
  intro y hy
  exact model_pullback_comp_at c.symm f A y
    (((hci y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] in
/-- The actual native exterior zero gives genuine chart closedness
for a smooth form; no arbitrary chart-naturalness premise remains. -/
theorem closed_of_exterior_zero (A : Form E M k) (hA : A.IsSmooth)
    (hz : ∀ p : M,A.exteriorDerivative p=0) : A.IsClosed := by
  intro p y hy
  rw [←exteriorDerivative_inChart A hA p y hy]
  change (A.exteriorDerivative ((chartAt E p).symm y)).compContinuousLinearMap
    (mfderiv IE IE (chartAt E p).symm y)=0
  rw [hz]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

theorem pullback_closed (f : M→N) (hf : ContMDiff IE IF ∞ f)
    (A : Form F N k) (hA : A.IsSmooth) (hc : A.IsClosed) :
    (Form.pullback (E := E) f A).IsClosed := by
  apply closed_of_exterior_zero _ (pullback_smooth f hf A hA)
  intro p
  have h:=exteriorDerivative_pullback_onOpen f isOpen_univ hf.contMDiffOn A hA p (mem_univ p)
  rw [globally_closed_exterior A hc] at h
  apply h.trans
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

variable [FiniteDimensional ℝ F]

/-- Actual pullback symplectic form along an actual native local
diffeomorphism differential. Smoothness and closedness are derived;
nondegeneracy uses the true inverse differential. -/
def symplecticPullback (f : M→N) (hf : ContMDiff IE IF ∞ f)
    (hd : ∀ p : M,(show E→L[ℝ]F from mfderiv IE IF f p).IsInvertible)
    (w : SymplecticForm F N) : SymplecticForm E M where
  form := Form.pullback (E := E) f w.form
  isSymplectic := by
    refine ⟨pullback_smooth f hf w.form w.isSymplectic.1,
      pullback_closed f hf w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
    intro p u hu
    let D : E→L[ℝ]F := mfderiv IE IF f p
    have hD : D.IsInvertible := hd p
    have hz : D u=0 := by
      apply w.isSymplectic.2.2 (f p) (D u)
      intro v
      have h:=hu (D.inverse v)
      change w.form (f p) (fun i : Fin 2=>D (![u,D.inverse v] i))=0 at h
      have hvec : (fun i : Fin 2=>D (![u,D.inverse v] i))=![D u,D (D.inverse v)] := by
        funext i
        fin_cases i <;>rfl
      rw [hvec,hD.self_apply_inverse] at h
      exact h
    exact hD.injective (hz.trans D.map_zero.symm)

def restrict (U : TopologicalSpace.Opens M) (w : SymplecticForm E M) : SymplecticForm E U :=
  symplecticPullback (Subtype.val : U→M) contMDiff_subtype_val
    (fun p=>by
      rw [Ch09OpenAmbientDerivative.subtype_mfderiv]
      exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩) w

theorem restrict_form (U : TopologicalSpace.Opens M) (w : SymplecticForm E M) (p : U) :
    (restrict U w).form p=(w.form p : E [⋀^Fin 2]→L[ℝ]ℝ) := by
  change (w.form (p:M)).compContinuousLinearMap (mfderiv IE IE (Subtype.val : U→M) p)=_
  rw [Ch09OpenAmbientDerivative.subtype_mfderiv]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

#print axioms model_pullback_comp_at
#print axioms pullback_smooth
#print axioms closed_of_exterior_zero
#print axioms pullback_closed
#print axioms symplecticPullback
#print axioms restrict_form
end CannasHarness.Smooth.Ch08NativeSymplecticPullback
