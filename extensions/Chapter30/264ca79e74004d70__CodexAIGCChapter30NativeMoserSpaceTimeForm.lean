import CannasHarness.CodexAIGCChapter30NativeMoserFixedSmoothEvolution

/-! The literal coupling-cylinder form with negative Moser primitive
as input. Its time-horizontal coefficient is the same actual affine
two-form, and its mixed coefficient cancels on the actual Moser field. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.Ch30NativeCouplingMoment
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,H×ℝ)
local notation "V" => H × ℝ

local instance moserSpaceTimeChart : ChartedSpace (H × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd H ℝ) (M × ℝ))

/-- The exact earlier coupling cylinder, with the identity projection
and the negative of the actual Moser primitive as one-form input.
Thus its expression is pr* A + d(t pr* η), with the positive mixed sign. -/
def nativeMoserSpaceTimeForm (A : Form H M 2) (η : Form H M 1) :
    Form V (M × ℝ) 2 :=
  nativeCouplingCylinderForm (id : M → M) A ((-1:ℝ) • η)

private theorem moserSpaceTime_fst_smooth :
    ContMDiff IC IH ∞ (@Prod.fst M ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

private theorem moserSpaceTime_snd_smooth :
    ContMDiff IC IR ∞ (@Prod.snd M ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

variable [IsManifold 𝓘(ℝ,H) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- Exact horizontal and mixed evaluation, with the signs of both
time terms. No ambient collar or substitute formal form is used. -/
theorem nativeMoserSpaceTimeForm_eval (A B : Form H M 2) (η : Form H M 1)
    (hη : η.IsSmooth) (hD : η.exteriorDerivative = B-A)
    (z : M × ℝ) (u v : H × ℝ) :
    Form.eval₂ (nativeMoserSpaceTimeForm A η) z u v =
      Form.eval₂ (nativeAffineTwoForms A B z.2) z.1 u.1 v.1 +
        u.2 * Form.eval₁ η z.1 v.1 - v.2 * Form.eval₁ η z.1 u.1 := by
  have hN : ((-1:ℝ) • η).IsSmooth := nativeFormSmooth_smul (-1) hη
  have hd : ((-1:ℝ) • η).exteriorDerivative = (-1:ℝ) • (B-A) := by
    rw [nativeExteriorDerivative_smul,hD]
  have h := nativeCouplingCylinder_eval (id : M → M) contMDiff_id A
    ((-1:ℝ) • η) hN z u v
  rw [hd,mfderiv_id] at h
  refine h.trans ?_
  change Form.eval₂ A z.1 u.1 v.1 -
      z.2 * ((-1:ℝ) * (Form.eval₂ B z.1 u.1 v.1-Form.eval₂ A z.1 u.1 v.1)) +
      ((-1:ℝ) * Form.eval₁ η z.1 u.1) * v.2 -
      ((-1:ℝ) * Form.eval₁ η z.1 v.1) * u.2 =
    (1-z.2)*Form.eval₂ A z.1 u.1 v.1 + z.2*Form.eval₂ B z.1 u.1 v.1 +
      u.2*Form.eval₁ η z.1 v.1 - v.2*Form.eval₁ η z.1 u.1
  ring

local instance moserSpaceTimeManifold : IsManifold 𝓘(ℝ,H×ℝ) ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,H)) (I' := 𝓘(ℝ,ℝ)) M ℝ

private def moserSpaceTimePotential (η : Form H M 1) : Form V (M × ℝ) 1 :=
  fun z => z.2 • (Form.pullback (E := V) Prod.fst ((-1:ℝ) • η)) z

private theorem moserSpaceTimePotential_smooth (η : Form H M 1) (hη : η.IsSmooth) :
    (moserSpaceTimePotential η).IsSmooth := by
  let C : Form V (M × ℝ) 1 := Form.pullback (E := V) Prod.fst ((-1:ℝ) • η)
  have hC : C.IsSmooth := nativePullback_isSmooth _ (nativeFormSmooth_smul (-1) hη)
    moserSpaceTime_fst_smooth
  intro p
  letI : ChartedSpace (H × ℝ) (H × ℝ) := chartedSpaceSelf (H × ℝ)
  let e := chartAt V p
  have he : ContMDiffOn IC IC ∞ e.symm e.target :=
    contMDiffOn_chart_symm (I := IC) (n := ∞) (x := p)
  have hf : ContDiffOn ℝ ∞ ((@Prod.snd M ℝ) ∘ e.symm) e.target :=
    (moserSpaceTime_snd_smooth.comp_contMDiffOn he).contDiffOn
  have h : Form.inChart (moserSpaceTimePotential η) p =
      fun y => ((@Prod.snd M ℝ) ∘ e.symm) y • Form.inChart C p y := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro f
    rfl
  rw [h]
  exact hf.smul (hC p)

/-- Smoothness of the same actual cylinder form used in the evaluation
formula. -/
theorem nativeMoserSpaceTimeForm_isSmooth (A : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hη : η.IsSmooth) :
    (nativeMoserSpaceTimeForm A η).IsSmooth := by
  let P : Form V (M × ℝ) 2 := Form.pullback (E := V) Prod.fst A
  let C := (moserSpaceTimePotential η).exteriorDerivative
  have hP : P.IsSmooth := nativePullback_isSmooth _ hA moserSpaceTime_fst_smooth
  have hC : C.IsSmooth := nativeExteriorDerivative_isSmooth _ (moserSpaceTimePotential_smooth η hη)
  change (P-C).IsSmooth
  rw [sub_eq_add_neg]
  exact nativeFormSmooth_add hP (by simpa only [neg_one_smul] using nativeFormSmooth_smul (-1) hC)

/-- Closure is proved for the same actual form, using pullback
naturality and the square of the actual exterior derivative. -/
theorem nativeMoserSpaceTimeForm_isClosed (A : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hη : η.IsSmooth) :
    (nativeMoserSpaceTimeForm A η).IsClosed := by
  let P : Form V (M × ℝ) 2 := Form.pullback (E := V) Prod.fst A
  let K := moserSpaceTimePotential η
  have hP : P.IsSmooth := nativePullback_isSmooth _ hA moserSpaceTime_fst_smooth
  have hK : K.IsSmooth := moserSpaceTimePotential_smooth η hη
  have hK' : (-K.exteriorDerivative).IsSmooth := by
    simpa only [neg_one_smul] using
      nativeFormSmooth_smul (-1) (nativeExteriorDerivative_isSmooth K hK)
  have hdA : A.exteriorDerivative = 0 := by
    funext p
    let e := chartAt H p
    change (extDerivWithin (Form.inChart A p) e.target (e p)).compContinuousLinearMap
      (mfderiv IH IH e p) = 0
    rw [hAc p (e p) (e.map_source (mem_chart_source H p))]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hdP : P.exteriorDerivative = 0 := by
    change (Form.pullback (E := V) Prod.fst A).exteriorDerivative = 0
    rw [nativeExteriorDerivative_pullback A hA moserSpaceTime_fst_smooth,
      hdA]
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hdK : (-K.exteriorDerivative).exteriorDerivative = 0 := by
    rw [← neg_one_smul ℝ K.exteriorDerivative,nativeExteriorDerivative_smul,
      nativeExteriorDerivative_squared K hK,smul_zero]
  have hzero : (nativeMoserSpaceTimeForm A η).exteriorDerivative = 0 := by
    change (P-K.exteriorDerivative).exteriorDerivative = 0
    rw [sub_eq_add_neg,nativeExteriorDerivative_add _ _ hP hK',hdP,hdK,add_zero]
  intro p y hy
  have h := nativeExteriorDerivative_inChart (nativeMoserSpaceTimeForm A η)
    (nativeMoserSpaceTimeForm_isSmooth A η hA hη) p hy
  rw [hzero,nativeInChart_zero] at h
  exact h.symm

variable [FiniteDimensional ℝ H]

/-- The actual augmented Moser vector, including physical time
speed, annihilates a horizontal spatial argument of the same
coupling-cylinder two-form. This also allows the true retiming
scalar, including zero at the ends of a flattened homotopy. -/
theorem nativeMoserSpaceTimeForm_actual_mixed_zero (A B : Form H M 2) (η : Form H M 1)
    (hη : η.IsSmooth) (hD : η.exteriorDerivative = B-A)
    (q : ℝ × M) (hq : q ∈ nativeMoserRegularDomain A B) (a : ℝ) (v : H) :
    Form.eval₂ (nativeMoserSpaceTimeForm A η) (q.2,q.1)
      (a • (nativeMoserJointSection A B η q).2,a) (v,0) = 0 := by
  let T : NativeAlt H 2 := nativeAffineTwoForms A B q.1 q.2
  let Y : H := (nativeMoserJointSection A B η q).2
  have hEq : T ![Y,v] = -η q.2 ![v] := nativeMoserTensorInverse_equation T hq (η q.2) v
  have hScale : T ![a • Y,v] = a * T ![Y,v] := by
    change (T.curryLeft (a • Y)) ![v] = a * (T.curryLeft Y) ![v]
    rw [map_smul]
    rfl
  rw [nativeMoserSpaceTimeForm_eval A B η hη hD]
  change T ![a • Y,v] + a * (η q.2 ![v]) - 0*(η q.2 ![a • Y]) = 0
  rw [hScale,hEq]
  ring

end CannasHarness.Smooth.Ch30NativeMoser
