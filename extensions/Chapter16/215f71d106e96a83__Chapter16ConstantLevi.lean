import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter16PotentialNaturality

/-! Exact real Hessian formula for the historical (1/4)d dᶜ potential
on a normed model with a constant genuine complex structure. No supplied
invariance, Nijenhuis or Levi identity is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16ConstantLevi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constant actual smooth almost complex structure on a model space. -/
def constantJ (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v) : AlmostComplexStructure E E where
  endomorphism := fun _ => A
  square_neg := fun _ v => hA v
  smooth := by
    intro p
    have heq : TangentEndomorphism.inChart (fun _ : E => A) p = fun _ : E => A := by
      ext x v
      unfold TangentEndomorphism.inChart
      rw [chartAt_self_eq]
      change ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) x).comp
        (A.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) x))) v = A v
      rw [mfderiv_id]
      rfl
    rw [heq]
    exact contDiff_const.contDiffOn

def primitive (A : E →L[ℝ] E) (ρ : E → ℝ) : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (-(fderiv ℝ ρ x).comp A)

/-- Exact one-form exterior derivative on an ordered native pair. -/
theorem extDeriv_one_pair (a : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x u v : E) :
    extDeriv a x ![u,v] = (fderiv ℝ a x) u ![v] - (fderiv ℝ a x) v ![u] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1 : ℤ) • ((fderiv ℝ a x) u ![v]) + (-1 : ℤ) • ((fderiv ℝ a x) v ![u]) = _
  simp [sub_eq_add_neg]

/-- True second derivative, including its sign and normalization. -/
theorem primitive_extDeriv_pair (A : E →L[ℝ] E) (ρ : E → ℝ) (x : E)
    (hρ : ContDiffAt ℝ ∞ ρ x) (u v : E) :
    extDeriv (primitive A ρ) x ![u,v] =
      -(fderiv ℝ (fderiv ℝ ρ) x u) (A v) + (fderiv ℝ (fderiv ℝ ρ) x v) (A u) := by
  let Q : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ).flip A
  let O : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let P := O.comp (-Q)
  have hD := (hρ.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hd := P.hasFDerivAt.comp x hD.hasFDerivAt
  have heq : primitive A ρ = P ∘ fderiv ℝ ρ := rfl
  rw [extDeriv_one_pair, heq, hd.fderiv]
  change -(fderiv ℝ (fderiv ℝ ρ) x u) (A v) - (-(fderiv ℝ (fderiv ℝ ρ) x v) (A u)) = _
  ring

/-- Native constant-J potential is exactly the historical operator. -/
theorem potential_pair (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v)
    (ρ : E → ℝ) (x : E) (hρ : ContDiffAt ℝ ∞ ρ x) (u v : E) :
    Form.eval₂ (potentialForm (constantJ A hA) ρ) x u v =
      (1/4 : ℝ) * (-(fderiv ℝ (fderiv ℝ ρ) x u) (A v) +
        (fderiv ℝ (fderiv ℝ ρ) x v) (A u)) := by
  have heq : dComplex (constantJ A hA) ρ = primitive A ρ := by
    funext z
    simp only [dComplex, constantJ, mfderiv_eq_fderiv]
    rfl
  unfold potentialForm Form.eval₂
  rw [heq]
  change (1/4 : ℝ) * Form.exteriorDerivative (primitive A ρ) x ![u,v] = _
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_model]
  exact congrArg (fun z : ℝ => (1/4 : ℝ) * z) (primitive_extDeriv_pair A ρ x hρ u v)

/-- Actual Hessian symmetry proves the genuine (1,1) property. -/
theorem potential_invariant (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v)
    (ρ : E → ℝ) (x : E) (hρ : ContDiffAt ℝ ∞ ρ x) (u v : E) :
    Form.eval₂ (potentialForm (constantJ A hA) ρ) x (A u) (A v) =
      Form.eval₂ (potentialForm (constantJ A hA) ρ) x u v := by
  rw [potential_pair A hA ρ x hρ,potential_pair A hA ρ x hρ]
  have hSym := hρ.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hA,hA,map_neg,map_neg,neg_neg,hSym (A u) v,hSym (A v) u]
  ring

#print axioms constantJ
#print axioms primitive_extDeriv_pair
#print axioms potential_pair
#print axioms potential_invariant
end CannasHarness.Smooth.Ch16ConstantLevi
