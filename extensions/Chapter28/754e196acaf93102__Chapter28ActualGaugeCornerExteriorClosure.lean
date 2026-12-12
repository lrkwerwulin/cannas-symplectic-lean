import CannasHarness.Chapter28ActualGaugeCornerRegularMeridian
import CannasHarness.Chapter28ActualConvexRadialTwoFormData

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Metric Module ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGaugeCornerRegularMeridian
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

/-- The native ordinary one-form in the actual signed physical moment
coordinates; values pair the physical covector direction with the
true period-one marked Lie tangent. -/
def actualStockGaugeAngleFormOperator (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) :
    Uᵃ→L[ℝ](Y S [⋀^Fin 1]→L[ℝ]ℝ) :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=Y S) (F:=ℝ) (0:Fin 1)).toContinuousLinearMap.comp
    (actualStockGaugeAngleOneFormOperator S R)

def actualStockGaugeAngleForm (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (ℓ:Y S→Uᵃ) :
    Y S→(Y S [⋀^Fin 1]→L[ℝ]ℝ) := actualStockGaugeAngleFormOperator S R∘ℓ

@[simp] theorem actualStockGaugeAngleFormOperator_apply (S:Finset I)
    (R:Basis (I⊕J) ℝ (N→ℝ)) (a:Uᵃ) (u:Fin 1→Y S) :
    actualStockGaugeAngleFormOperator S R a u=
      actualStockMixedMomentReadLinear S R (u 0) (actualStockMarkedAngleTangent R a) := rfl

/-- The differentiated pairing is explicitly computed. Closing it
on the open positive stratum forces vanishing of the actual native
WITHIN exterior derivative throughout the true smaller corner box. -/
theorem actualStockGaugeAngleForm_closedWithin_of_interior
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (p:Y S) (r ε:ℝ) (hr:0<r) (he:0<ε) (hp:p.2=0)
    (ℓ:Y S→Uᵃ) :
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let U := ball p ε∩Q
    ContDiffOn ℝ ∞ ℓ U→
    (∀x∈interior U,∀u v:Y S,
      actualStockMixedMomentReadLinear S R v (actualStockMarkedAngleTangent R (fderiv ℝ ℓ x u))=
      actualStockMixedMomentReadLinear S R u (actualStockMarkedAngleTangent R (fderiv ℝ ℓ x v)))→
    ContDiffOn ℝ ∞ (actualStockGaugeAngleForm S R ℓ) U ∧
      ∀x∈U,extDerivWithin (actualStockGaugeAngleForm S R ℓ) U x=0 := by
  intro Q U hℓ hSym
  obtain ⟨_,_,hDen,hUn⟩ := actualGaugeCornerBox_dense_interior S p r ε hr he hp
  let Dₘ := actualStockMixedMomentReadLinear S R
  let Jᵥ := actualStockMarkedAngleTangent R
  let Dℓ := fderivWithin ℝ ℓ U
  have hDℓ : ContinuousOn Dℓ U := (hℓ.fderivWithin hUn (by simp : ∞+1≤(∞:ℕ∞ω))).continuousOn
  have hFull (x:Y S) (hx:x∈U) (u v:Y S) :
      Dₘ v (Jᵥ (Dℓ x u))=Dₘ u (Jᵥ (Dℓ x v)) := by
    let f : Y S→ℝ := fun z↦Dₘ v (Jᵥ (Dℓ z u))
    let g : Y S→ℝ := fun z↦Dₘ u (Jᵥ (Dℓ z v))
    have hf : ContinuousWithinAt f (interior U) x :=
      (((Dₘ v).continuous.comp (Jᵥ.continuous.comp (continuous_eval_const u))).comp_continuousOn hDℓ x hx).mono interior_subset
    have hg : ContinuousWithinAt g (interior U) x :=
      (((Dₘ u).continuous.comp (Jᵥ.continuous.comp (continuous_eval_const v))).comp_continuousOn hDℓ x hx).mono interior_subset
    have hh : f=ᶠ[𝓝[interior U] x]g := eventually_mem_nhdsWithin.mono fun y hy↦by
      have h : Dℓ y=fderiv ℝ ℓ y := fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)
      change Dₘ v (Jᵥ (Dℓ y u))=Dₘ u (Jᵥ (Dℓ y v))
      rw [h]
      exact hSym y hy u v
    letI : NeBot (𝓝[interior U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hDen hx)
    exact tendsto_nhds_unique hf (hg.congr' hh.symm)
  let op := actualStockGaugeAngleFormOperator S R
  refine ⟨op.contDiff.comp_contDiffOn hℓ,?_⟩
  intro x hx
  have hd := op.hasFDerivAt.comp_hasFDerivWithinAt x
    (((hℓ.differentiableOn (by simp)) x hx).hasFDerivWithinAt)
  have hF : fderivWithin ℝ (actualStockGaugeAngleForm S R ℓ) U x=op.comp (Dℓ x) :=
    hd.fderivWithin (hUn x hx)
  rw [extDerivWithin,hF]
  ext v
  have hV : v=![v 0,v 1] := by funext i;fin_cases i <;> rfl
  rw [hV,actualRadialAlternatize_one_eval]
  change Dₘ (v 1) (Jᵥ (Dℓ x (v 0)))-Dₘ (v 0) (Jᵥ (Dℓ x (v 1)))=0
  exact sub_eq_zero.mpr (hFull x hx _ _)

#print axioms actualStockGaugeAngleFormOperator_apply
#print axioms actualStockGaugeAngleForm_closedWithin_of_interior
end CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
