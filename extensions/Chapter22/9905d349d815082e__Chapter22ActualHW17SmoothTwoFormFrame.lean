import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Degree-two continuous alternation and smooth local right inverses of
a surjective family at a finite-dimensional point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Topology
open Function Set Filter
namespace CannasHarness.Smooth.Ch22HW17

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Alt1" => F [⋀^Fin 1]→L[ℝ] ℝ
local notation "Alt2" => F [⋀^Fin 2]→L[ℝ] ℝ
local notation "Bilin" => (F →L[ℝ] F →L[ℝ] ℝ)

def actualAltTwoFromBilinear : Bilin →L[ℝ] Alt2 :=
  let L : (F →L[ℝ] ℝ) →L[ℝ] Alt1 :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  let P : Bilin →L[ℝ] (F →L[ℝ] Alt1) :=
    (ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) Alt1) L
  (1/2 : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ).comp P

theorem actualAltTwoFromBilinear_apply (B : Bilin) (u v : F) :
    actualAltTwoFromBilinear B ![u,v] = (B u v - B v u) / 2 := by
  let L : (F →L[ℝ] ℝ) →L[ℝ] Alt1 :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  change (1/2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin (L.comp B) ![u,v] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  change (1/2 : ℝ) • ((-1 : ℤ)^0 • B u v + (-1 : ℤ)^1 • B v u) = _
  norm_num
  ring

theorem actualAltTwoFromBilinear_apply_skew (B : Bilin)
    (hB : ∀ u v, B u v = -B v u) (u v : F) :
    actualAltTwoFromBilinear B ![u,v] = B u v := by
  rw [actualAltTwoFromBilinear_apply,hB v u]
  ring

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F]

/-- A family of linear maps that is smooth and onto at one point has an
actual smooth right inverse near that point. -/
theorem actualSmoothLocalRightInverse {A : P → E →L[ℝ] F} {x : P}
    (hA : ContDiffAt ℝ ∞ A x) (hsurj : Function.Surjective (A x)) :
    ∃ S : P → F →L[ℝ] E, ContDiffAt ℝ ∞ S x ∧
      ∀ᶠ y in 𝓝 x, (A y).comp (S y) = ContinuousLinearMap.id ℝ F := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨s,hs⟩ := (A x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  let S0 : F →L[ℝ] E := LinearMap.toContinuousLinearMap s
  let B : P → F →L[ℝ] F := fun y => (A y).comp S0
  have hB : ContDiffAt ℝ ∞ B x := hA.clm_comp contDiffAt_const
  let e₀ := ContinuousLinearEquiv.refl ℝ F
  have hb : B x = (e₀ : F →L[ℝ] F) := by
    ext v
    exact LinearMap.congr_fun hs v
  have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (B x) := by
    rw [hb]
    exact contDiffAt_map_inverse e₀
  let S : P → F →L[ℝ] E := fun y => S0.comp (B y).inverse
  have hS : ContDiffAt ℝ ∞ S x := contDiffAt_const.clm_comp (hi.comp x hB)
  refine ⟨S,hS,?_⟩
  have hN : Set.range ((↑) : (F ≃L[ℝ] F) → (F →L[ℝ] F)) ∈ 𝓝 (B x) := by
    rw [hb]
    exact e₀.nhds
  filter_upwards [hB.continuousAt hN] with y hy
  obtain ⟨e,he⟩ := hy
  change (A y).comp (S0.comp (B y).inverse) = _
  rw [← ContinuousLinearMap.comp_assoc]
  change (B y).comp (B y).inverse = _
  rw [← he, ContinuousLinearMap.inverse_equiv,e.coe_comp_coe_symm]

omit [FiniteDimensional ℝ F] in
def actualPullbackRealBilin (C : E →L[ℝ] E →L[ℝ] ℝ) (S : F →L[ℝ] E) : Bilin :=
  (((C.comp S).flip).comp S).flip

omit [FiniteDimensional ℝ F] in
theorem actualPullbackRealBilin_apply (C : E →L[ℝ] E →L[ℝ] ℝ) (S : F →L[ℝ] E) (u v : F) :
    actualPullbackRealBilin C S u v = C (S u) (S v) := rfl

omit [FiniteDimensional ℝ F] in
theorem actualSmoothBilinTwoSlot {C : P → E →L[ℝ] E →L[ℝ] ℝ} {S : P → F →L[ℝ] E} {x : P}
    (hC : ContDiffAt ℝ ∞ C x) (hS : ContDiffAt ℝ ∞ S x) :
    ContDiffAt ℝ ∞ (fun t => actualPullbackRealBilin (C t) (S t)) x := by
  let L₁ : (F →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F E ℝ).toLinearIsometry.toContinuousLinearMap
  let L₂ : Bilin →L[ℝ] Bilin :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toLinearIsometry.toContinuousLinearMap
  have hc1 : ContDiffAt ℝ ∞ (fun t => (C t).comp (S t)) x := hC.clm_comp hS
  have h₁ : ContDiff ℝ ∞ (fun z : F →L[ℝ] E →L[ℝ] ℝ => L₁ z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F →L[ℝ] E →L[ℝ] ℝ) (F := E →L[ℝ] F →L[ℝ] ℝ) L₁
  have h₂ : ContDiff ℝ ∞ (fun z : Bilin => L₂ z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Bilin) (F := Bilin) L₂
  have hS' : ContDiffAt ℝ ∞ (fun t => (L₁ ((C t).comp (S t))).comp (S t)) x :=
    (h₁.contDiffAt.comp x hc1).clm_comp hS
  exact h₂.contDiffAt.comp x hS'

omit [FiniteDimensional ℝ F] in
theorem actualSmoothAltTwoPullback {C : P → E →L[ℝ] E →L[ℝ] ℝ} {S : P → F →L[ℝ] E} {x : P}
    (hC : ContDiffAt ℝ ∞ C x) (hS : ContDiffAt ℝ ∞ S x) :
    ContDiffAt ℝ ∞ (fun t => actualAltTwoFromBilinear (actualPullbackRealBilin (C t) (S t))) x := by
  have ha : ContDiff ℝ ∞ (actualAltTwoFromBilinear : Bilin →L[ℝ] Alt2) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Bilin) (F := Alt2) _
  exact ha.contDiffAt.comp x (actualSmoothBilinTwoSlot hC hS)

#print axioms actualAltTwoFromBilinear_apply
#print axioms actualAltTwoFromBilinear_apply_skew
#print axioms actualSmoothLocalRightInverse
#print axioms actualSmoothBilinTwoSlot
#print axioms actualSmoothAltTwoPullback
end CannasHarness.Smooth.Ch22HW17
