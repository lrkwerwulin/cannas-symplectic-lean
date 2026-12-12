import CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv

variable {N:Type} [Fintype N]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Vᵇ" => (V→L[ℝ]ℝ)

/-- The physical period-one angle is recovered from the literal
within differential of the scalar, including the boundary of Q. -/
def actualPhysicalGaugeAngle (Q:Set V) (f:V→ℝ) : V→Vᵃ :=
  (actualOriginalPhysicalAngleEquiv (N:=N)).symm∘fderivWithin ℝ f Q

theorem actualPhysicalGaugeAngle_of_hasFDerivWithinAt
    (Q:Set V) (f:V→ℝ) (v:V) (a:Vᵃ) (hu:UniqueDiffWithinAt ℝ Q v)
    (h:HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector a) Q v) :
    actualPhysicalGaugeAngle Q f v=a := by
  change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ f Q v)=a
  rw [h.fderivWithin hu,←actualOriginalPhysicalAngleEquiv_apply]
  exact (actualOriginalPhysicalAngleEquiv (N:=N)).symm_apply_apply a

theorem actualPhysicalGaugeAngle_covector (Q:Set V) (f:V→ℝ) (v w:V) :
    w (actualStockPeriodExponentialJet (actualPhysicalGaugeAngle Q f v))=fderivWithin ℝ f Q v w :=
  actualOriginalPhysicalAngleEquiv_symm_eval (fderivWithin ℝ f Q v) w

theorem actualPhysicalGaugeAngle_contDiffOn
    (Q:Set V) (f:V→ℝ) (hu:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) :
    ContDiffOn ℝ ∞ (actualPhysicalGaugeAngle Q f) Q :=
  (actualOriginalPhysicalAngleEquiv (N:=N)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hf.fderivWithin hu (by simp))

/-- The differential of the recovered actual period angle. This
uses the genuine within Hessian, not an extension across a face. -/
def actualPhysicalGaugeAngleDifferential (Q:Set V) (f:V→ℝ) (v:V) : V→L[ℝ]Vᵃ :=
  (actualOriginalPhysicalAngleEquiv (N:=N)).symm.toContinuousLinearMap.comp
    (fderivWithin ℝ (fderivWithin ℝ f Q) Q v)

set_option backward.isDefEq.respectTransparency true in
theorem actualPhysicalGaugeAngle_hasFDerivWithinAt
    (Q:Set V) (f:V→ℝ) (hu:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) (v:V) (hv:v∈Q) :
    HasFDerivWithinAt (actualPhysicalGaugeAngle Q f) (actualPhysicalGaugeAngleDifferential Q f v) Q v := by
  have hn : (1:ℕ∞ω)+1≤∞ := WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)+1≤⊤)
  have h : ContDiffOn ℝ (1:ℕ∞ω) (fderivWithin ℝ f Q) Q := hf.fderivWithin hu hn
  have hd := (h.differentiableOn (by simp) v hv).hasFDerivWithinAt
  let e := (actualOriginalPhysicalAngleEquiv (N:=N)).symm.toContinuousLinearMap
  have he : HasFDerivAt e e (fderivWithin ℝ f Q v) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Vᵇ) (F:=Vᵃ) e
  exact HasFDerivAt.comp_hasFDerivWithinAt v he hd

/-- The moving-angle cross terms agree at every physical point of
a full-dimensional convex corner, including its true zero faces. -/
theorem actualPhysicalGaugeAngleDifferential_pair_symm
    (Q:Set V) (f:V→ℝ) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty)
    (hf:ContDiffOn ℝ ∞ f Q) (v:V) (hv:v∈Q) (u w:V) :
    w (actualStockPeriodExponentialJet (actualPhysicalGaugeAngleDifferential Q f v u))=
      u (actualStockPeriodExponentialJet (actualPhysicalGaugeAngleDifferential Q f v w)) := by
  have hcl : v∈closure (interior Q) :=
    (hQ.closure_interior_eq_closure_of_nonempty_interior hi).symm ▸ subset_closure hv
  have hn : minSmoothness ℝ 2≤∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)
  have hs := (hf v hv).isSymmSndFDerivWithinAt hn (uniqueDiffOn_convex hQ hi) hcl hv
  let H := fderivWithin ℝ (fderivWithin ℝ f Q) Q v
  exact (actualOriginalPhysicalAngleEquiv_symm_eval (H u) w).trans
    ((hs u w).trans (actualOriginalPhysicalAngleEquiv_symm_eval (H w) u).symm)

theorem actualPhysicalGaugeAngle_sub
    (Q:Set V) (f g:V→ℝ) (v:V) (hU:UniqueDiffWithinAt ℝ Q v)
    (hf:DifferentiableWithinAt ℝ f Q v) (hg:DifferentiableWithinAt ℝ g Q v) :
    actualPhysicalGaugeAngle Q (fun w↦f w-g w) v=
      actualPhysicalGaugeAngle Q f v-actualPhysicalGaugeAngle Q g v := by
  have h := (hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt).fderivWithin hU
  change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ (f-g) Q v)=_
  rw [h]
  exact _root_.map_sub (actualOriginalPhysicalAngleEquiv (N:=N)).symm _ _

#print axioms actualPhysicalGaugeAngle_of_hasFDerivWithinAt
#print axioms actualPhysicalGaugeAngle_contDiffOn
#print axioms actualPhysicalGaugeAngle_hasFDerivWithinAt
#print axioms actualPhysicalGaugeAngleDifferential_pair_symm
#print axioms actualPhysicalGaugeAngle_sub
end CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
