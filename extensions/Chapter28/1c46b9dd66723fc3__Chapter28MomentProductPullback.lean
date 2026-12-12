import CannasHarness.Chapter28MomentProductDifferential

/-!
# Exact pullback of the original symplectic form in moment coordinates

With i_{X#}ω=d〈μ,X〉 the mixed part is β(X)−α(Y). The base two-form
is the ACTUAL section pullback, not an assumed or discarded error term.
No primitive/gauge or canonical action-angle normalization is asserted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27RegularMomentKernel
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductDifferential
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
local notation "IM" => 𝓘(ℝ,E)

/-- The remaining base form is literally the original section pullback. -/
def baseTwoForm (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M) :
    Form (D →L[ℝ] ℝ) (D →L[ℝ] ℝ) 2 := Form.pullback (momentSection C) w.form

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem baseTwoForm_eval (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (ξ α β : D →L[ℝ] ℝ) :
    Form.eval₂ (baseTwoForm C w) ξ α β =
      nativeBilin w (momentSection C ξ) (sectionDifferential C ξ α) (sectionDifferential C ξ β) := by
  rw [nativeBilin_apply]
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (momentSection C ξ)).compContinuousLinearMap (sectionDifferential C ξ)) ![α,β] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem native_skew (w : SymplecticForm E M) (x : M) (u v : E) :
    nativeBilin w x u v = -nativeBilin w x v u := by
  rw [nativeBilin_apply,nativeBilin_apply]
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w.form x
  have H := A.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i; fin_cases i <;> rfl
  change A ((![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1) = -A ![v,u] at H
  rw [he] at H
  exact H

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Mixed contraction is fixed by the original Hamiltonian convention. -/
theorem product_hamiltonian_mixed (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (X : D)
    (v : D × (D →L[ℝ] ℝ)) :
    nativeBilin w (C.product (g,ξ)) (ψ.fundamental X (C.product (g,ξ)))
      (productDifferential C g ξ v) = v.2 X := by
  let ev : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have he := mfderiv_comp (C.product (g,ξ)) ev.differentiableAt.mdifferentiableAt
    (hm.smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,ev.fderiv] at he
  have h := congrArg (fun A : E →L[ℝ] ℝ ↦ A (productDifferential C g ξ v)) he
  change mfderiv IM 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) (C.product (g,ξ))
    (productDifferential C g ξ v) = _ at h
  rw [hm.hamiltonian] at h
  rw [nativeBilin_apply]
  exact h.trans (congrArg (fun η : D →L[ℝ] ℝ ↦ η X) (product_moment C w hm g hξ v))

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Horizontal pairing is the actual section two-form, independently of g. -/
theorem product_horizontal_pairing (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hsym : ψ.IsSymplectic w)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (α β : D →L[ℝ] ℝ) :
    nativeBilin w (C.product (g,ξ)) (productDifferential C g ξ (0,α))
      (productDifferential C g ξ (0,β)) = Form.eval₂ (baseTwoForm C w) ξ α β := by
  rw [product_horizontal C g hξ α,product_horizontal C g hξ β,C.equivariant g ξ hξ,
    baseTwoForm_eval,nativeBilin_apply,nativeBilin_apply]
  have H := congrFun (hsym g) (momentSection C ξ)
  have h := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦
    A ![sectionDifferential C ξ α,sectionDifferential C ξ β]) H
  change (w.form (ψ.action g (momentSection C ξ)))
      (mfderiv IM IM (ψ.action g) (momentSection C ξ) ∘
        (![sectionDifferential C ξ α,sectionDifferential C ξ β] : Fin 2 → E)) = _ at h
  have he : mfderiv IM IM (ψ.action g) (momentSection C ξ) ∘
      (![sectionDifferential C ξ α,sectionDifferential C ξ β] : Fin 2 → E) =
      ![mfderiv IM IM (ψ.action g) (momentSection C ξ) (sectionDifferential C ξ α),
        mfderiv IM IM (ψ.action g) (momentSection C ξ) (sectionDifferential C ξ β)] := by
    funext i; fin_cases i <;> rfl
  rw [he] at h
  exact h

/-- Exact original-form formula with native right translation of identity Lie vectors. -/
theorem product_pullback_shifted (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U)
    (X Y : D) (α β : D →L[ℝ] ℝ) :
    nativeBilin w (C.product (g,ξ))
      (productDifferential C g ξ (groupShift g X,α))
      (productDifferential C g ξ (groupShift g Y,β)) =
      β X - α Y + Form.eval₂ (baseTwoForm C w) ξ α β := by
  let B := nativeBilin w (C.product (g,ξ))
  let d := productDifferential C g ξ
  let f (Z : D) : E := ψ.fundamental Z (C.product (g,ξ))
  have hvert (Z : D) : d (groupShift g Z,0) = f Z := product_vertical C g hξ Z
  have hd (Z : D) (η : D →L[ℝ] ℝ) : d (groupShift g Z,η) = f Z + d (0,η) := by
    rw [← hvert Z,← map_add]
    congr 1
    ext <;> simp
  have hvv : B (f X) (f Y) = 0 := by
    rw [← hvert Y]
    exact product_hamiltonian_mixed C w hm g hξ X (groupShift g Y,0)
  have hmix : B (f X) (d (0,β)) = β X := product_hamiltonian_mixed C w hm g hξ X (0,β)
  have hmix' : B (d (0,α)) (f Y) = -α Y := by
    rw [native_skew]
    exact congrArg Neg.neg (product_hamiltonian_mixed C w hm g hξ Y (0,α))
  have hhor : B (d (0,α)) (d (0,β)) = Form.eval₂ (baseTwoForm C w) ξ α β :=
    product_horizontal_pairing C w hsym g hξ α β
  change B (d (groupShift g X,α)) (d (groupShift g Y,β)) = _
  rw [hd,hd]
  simp only [map_add,LinearMap.add_apply]
  rw [hvv,hmix,hmix',hhor]
  ring

/-- The actual product pullback tensor, using the native product model. -/
def productTwoForm (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (y : G × (D →L[ℝ] ℝ)) : (D × (D →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (C.product y)).compContinuousLinearMap (productDifferential C y.1 y.2)

/-- Full pullback on arbitrary ACTUAL product tangent vectors. -/
theorem product_pullback (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U)
    (u v : D × (D →L[ℝ] ℝ)) :
    productTwoForm C w (g,ξ) ![u,v] =
      v.2 (groupLog g u.1) - u.2 (groupLog g v.1) +
        Form.eval₂ (baseTwoForm C w) ξ u.2 v.2 := by
  have H := product_pullback_shifted C w hm hsym g hξ
    (groupLog g u.1) (groupLog g v.1) u.2 v.2
  rw [groupShift_log,groupShift_log] at H
  rw [nativeBilin_apply] at H
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (C.product (g,ξ))).compContinuousLinearMap
    (productDifferential C g ξ)) ![u,v] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : productDifferential C g ξ ∘ (![u,v] : Fin 2 → (D × (D →L[ℝ] ℝ))) =
      ![productDifferential C g ξ u,productDifferential C g ξ v] := by
    funext i; fin_cases i <;> rfl
  rw [he]
  exact H

end CannasHarness.Chapter28MomentProductPullback
