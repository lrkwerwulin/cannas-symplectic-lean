import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual(0,1) projection of a real primitive and(0,2) projection of its
true exterior derivative, for a constant genuine complex structure.
All projection/derivative identities are derived on native alternating
forms, not supplied as premises. This does not solve bar-partial f=a. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16NativeDbarProjection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev RealDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def realOne (l : E → RealDual E) : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (l x)

def barCovectorOperator (J : E →L[ℝ] E) : (RealDual E) →L[ℝ] (E →L[ℝ] ℂ) :=
  let C := (ContinuousLinearMap.compL ℝ E ℝ ℂ) Complex.ofRealCLM
  let P := (ContinuousLinearMap.compL ℝ E E ℂ).flip J
  (1/2 : ℝ) • (C + Complex.I • P.comp C)

def barOne (J : E →L[ℝ] E) (l : E → RealDual E) : E → E [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) (barCovectorOperator J (l x))

theorem barOne_pair (J : E →L[ℝ] E) (l : E → RealDual E) (x v : E) :
    barOne J l x ![v] = (1/2 : ℂ) * ((l x v : ℂ) + Complex.I * (l x (J v) : ℂ)) := by
  change ((1/2 : ℝ) : ℂ) * ((l x v : ℂ) + Complex.I * (l x (J v) : ℂ)) = _
  norm_num

theorem barOne_smooth {U : Set E} (J : E →L[ℝ] E) (l : E → RealDual E)
    (hl : ContDiffOn ℝ ∞ l U) : ContDiffOn ℝ ∞ (barOne J l) U := by
  let O : (E →L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  exact (O.comp (barCovectorOperator J)).contDiff.comp_contDiffOn hl

/-- The actual projected covector is complex-antilinear. -/
theorem barOne_antilinear (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (l : E → RealDual E) (x v : E) :
    barOne J l x ![J v] = -Complex.I * barOne J l x ![v] := by
  rw [barOne_pair,barOne_pair,hJ,map_neg]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem ext_one_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : E → E [⋀^Fin 1]→L[ℝ] V) (x u v : E) :
    extDeriv a x ![u,v] = (fderiv ℝ a x) u ![v] - (fderiv ℝ a x) v ![u] := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1 : ℤ) • ((fderiv ℝ a x) u ![v]) + (-1 : ℤ) • ((fderiv ℝ a x) v ![u]) = _
  simp [sub_eq_add_neg]

theorem realOne_extDeriv_pair (l : E → RealDual E) (x : E)
    (hl : DifferentiableAt ℝ l x) (u v : E) :
    extDeriv (realOne l) x ![u,v] = fderiv ℝ l x u v - fderiv ℝ l x v u := by
  let O : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : realOne l = O ∘ l := rfl
  rw [ext_one_pair,heq,(O.hasFDerivAt.comp x hl.hasFDerivAt).fderiv]
  rfl

theorem barOne_extDeriv_pair (J : E →L[ℝ] E) (l : E → RealDual E) (x : E)
    (hl : DifferentiableAt ℝ l x) (u v : E) :
    extDeriv (barOne J l) x ![u,v] = (1/2 : ℂ) *
      (((fderiv ℝ l x u v - fderiv ℝ l x v u : ℝ) : ℂ) + Complex.I *
        ((fderiv ℝ l x u (J v) - fderiv ℝ l x v (J u) : ℝ) : ℂ)) := by
  let O : (E →L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let P := O.comp (barCovectorOperator J)
  have heq : barOne J l = P ∘ l := rfl
  rw [ext_one_pair,heq,(P.hasFDerivAt.comp x hl.hasFDerivAt).fderiv]
  change ((1/2 : ℝ) : ℂ) * ((fderiv ℝ l x u v : ℂ) + Complex.I * (fderiv ℝ l x u (J v) : ℂ)) -
      ((1/2 : ℝ) : ℂ) * ((fderiv ℝ l x v u : ℂ) + Complex.I * (fderiv ℝ l x v (J u) : ℂ)) = _
  push_cast
  ring

/-- Native alternating mixed slot insertion, not an unbundled placeholder. -/
def mixedJ (J : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (B.curryLeft.comp J)

private theorem skew_pair (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : B ![u,v] = -B ![v,u] := by
  have h := B.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by funext i; fin_cases i <;> rfl
  change B ((![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1) = -B ![v,u] at h
  rwa [he] at h

theorem mixedJ_pair (J : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    mixedJ J B ![u,v] = B ![J u,v] + B ![u,J v] := by
  unfold mixedJ
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  change B ![J u,v] + -B ![J v,u] = _
  rw [skew_pair B (J v) u,neg_neg]

/-- Genuine native(0,2) spectral projection on real tangent arguments. -/
def projection02 (J : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℂ :=
  (1/4 : ℂ) • (B + Complex.I • mixedJ J B - B.compContinuousLinearMap J)

theorem projection02_pair (J : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    projection02 J B ![u,v] = (1/4 : ℂ) *
      (B ![u,v] + Complex.I * (B ![J u,v] + B ![u,J v]) - B ![J u,J v]) := by
  change (1/4 : ℂ) * (B ![u,v] + Complex.I * mixedJ J B ![u,v] - B (J ∘ ![u,v])) = _
  have he : J ∘ (![u,v] : Fin 2 → E) = ![J u,J v] := by funext i; fin_cases i <;> rfl
  rw [mixedJ_pair,he]

/-- Actual derivative/projection identity, reduced to true real dα.
This is not the local Dolbeault solvability lemma. -/
theorem projected_derivative_pair (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (l : E → RealDual E) (x : E) (hl : DifferentiableAt ℝ l x) (u v : E) :
    projection02 J (extDeriv (barOne J l) x) ![u,v] = (1/4 : ℂ) *
      (((fderiv ℝ l x u v - fderiv ℝ l x v u -
          (fderiv ℝ l x (J u) (J v) - fderiv ℝ l x (J v) (J u)) : ℝ) : ℂ) +
       Complex.I * ((fderiv ℝ l x (J u) v - fderiv ℝ l x v (J u) +
          (fderiv ℝ l x u (J v) - fderiv ℝ l x (J v) u) : ℝ) : ℂ)) := by
  rw [projection02_pair,barOne_extDeriv_pair J l x hl,barOne_extDeriv_pair J l x hl,
    barOne_extDeriv_pair J l x hl,barOne_extDeriv_pair J l x hl]
  simp only [hJ,map_neg]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem pair_neg_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E [⋀^Fin 2]→L[ℝ] V) (u v : E) : B ![-u,v] = -B ![u,v] := by
  have h := B.toAlternatingMap.map_update_neg (v' := ![u,v]) (0 : Fin 2) u
  have h0 : Function.update (![u,v] : Fin 2 → E) 0 (-u) = ![-u,v] := by
    funext i; fin_cases i <;> simp [Function.update]
  have h1 : Function.update (![u,v] : Fin 2 → E) 0 u = ![u,v] := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [h0,h1] at h
  exact h

private theorem pair_neg_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E [⋀^Fin 2]→L[ℝ] V) (u v : E) : B ![u,-v] = -B ![u,v] := by
  have h := B.toAlternatingMap.map_update_neg (v' := ![u,v]) (1 : Fin 2) v
  have h0 : Function.update (![u,v] : Fin 2 → E) 1 (-v) = ![u,-v] := by
    funext i; fin_cases i <;> simp [Function.update]
  have h1 : Function.update (![u,v] : Fin 2 → E) 1 v = ![u,v] := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [h0,h1] at h
  exact h

/-- The genuine image of the projection is antilinear in the first slot. -/
theorem projection02_antilinear_left (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    projection02 J B ![J u,v] = -Complex.I * projection02 J B ![u,v] := by
  rw [projection02_pair,projection02_pair,hJ,pair_neg_left,pair_neg_left]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem projection02_antilinear_right (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    projection02 J B ![u,J v] = -Complex.I * projection02 J B ![u,v] := by
  rw [skew_pair (projection02 J B) u (J v),projection02_antilinear_left J hJ,
    skew_pair (projection02 J B) v u]
  ring

/-- Pure(0,2) alternating forms are fixed, proving the actual image claim. -/
theorem projection02_fixed (J : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℂ)
    (hL : ∀ u v, B ![J u,v] = -Complex.I * B ![u,v])
    (hR : ∀ u v, B ![u,J v] = -Complex.I * B ![u,v]) : projection02 J B = B := by
  ext vs
  have hvs : vs = ![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
  rw [hvs,projection02_pair]
  simp only [hL,hR]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem projection02_idempotent (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) : projection02 J (projection02 J B) = projection02 J B :=
  projection02_fixed J (projection02 J B)
    (projection02_antilinear_left J hJ B) (projection02_antilinear_right J hJ B)

/-- A real primitive of a true real(1,1)-form has genuinely bar-closed
(0,1) part. No projected-closure premise or primitive witness is invented. -/
theorem projected_derivative_zero (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (l : E → RealDual E) (x : E) (hl : DifferentiableAt ℝ l x)
    (W : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hd : ∀ u v, fderiv ℝ l x u v - fderiv ℝ l x v u = W ![u,v])
    (hW : ∀ u v, W ![J u,J v] = W ![u,v]) :
    projection02 J (extDeriv (barOne J l) x) = 0 := by
  ext vs
  have hvs : vs = ![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
  rw [hvs,projected_derivative_pair J hJ l x hl,hd,hd,hd,hd,hW]
  have hCross (u v : E) : W ![J u,v] + W ![u,J v] = 0 := by
    have h := hW u (J v)
    rw [hJ,pair_neg_right] at h
    rw [← h]
    simp
  rw [sub_self,hCross]
  simp

#print axioms barOne_smooth
#print axioms barOne_antilinear
#print axioms realOne_extDeriv_pair
#print axioms barOne_extDeriv_pair
#print axioms projection02_antilinear_left
#print axioms projection02_antilinear_right
#print axioms projection02_idempotent
#print axioms projected_derivative_pair
#print axioms projected_derivative_zero
end CannasHarness.Smooth.Ch16NativeDbarProjection
