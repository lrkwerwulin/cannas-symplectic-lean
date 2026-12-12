import CannasHarness.Chapter28ActualNativeMoserFieldChart
import CannasHarness.Chapter28ActualConvexRadialTwoFormData

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualNativeMoserFieldSymmetry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- The inverse-contraction field is physically equivariant
for the actual native diffeomorphism, from preservation of the
original pencil and the actual primitive. -/
theorem actualNativeMoserInverseField_equivariant
    (P:ℝ→Form E M 2) (α:Form E M 1) (t:ℝ) (p:M)
    (f:Diffeomorph Iₘ Iₘ M M ∞)
    (hp:actualNativeComparisonPointRadicalZero (P t) p)
    (hq:actualNativeComparisonPointRadicalZero (P t) (f p))
    (hP:∀u v:E,let D : E→L[ℝ]E := mfderiv Iₘ Iₘ (f:M→M) p
      Form.eval₂ (P t) (f p) (D u) (D v)=Form.eval₂ (P t) p u v)
    (hα:Form.pullback (f:M→M) α p=α p) :
    let D : E→L[ℝ]E := mfderiv Iₘ Iₘ (f:M→M) p
    actualNativeMoserInverseField P α t (f p)=D (actualNativeMoserInverseField P α t p) := by
  let D : E≃L[ℝ]E := f.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) p
  let X := actualNativeMoserInverseField P α t p
  let Y := actualNativeMoserInverseField P α t (f p)
  let B : A₂ := P t (f p)
  have hg (v:E) : Form.eval₁ α (f p) (D v)=Form.eval₁ α p v := by
    have h := congrArg (fun B:A₁↦B ![v]) hα
    let a : A₁ := α (f p)
    change a (D ∘ ![v])= (α p) ![v] at h
    have hv : D ∘ ![v]=![D v] := by funext i; fin_cases i; rfl
    exact (congrArg a hv).symm.trans h
  show Y=D X
  apply (radicalZero_iff_curry_injective B).mp hq
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w=![w 0] := by funext i; fin_cases i; rfl
  rw [hw]
  let v := D.symm (w 0)
  have hv : D v=w 0 := D.apply_symm_apply _
  change Form.eval₂ (P t) (f p) Y (w 0)=Form.eval₂ (P t) (f p) (D X) (w 0)
  rw [←hv]
  exact (actualNativeMoserInverseField_contraction_eval P α t (f p) hq (D v)).trans
    ((congrArg Neg.neg (hg v)).trans
      ((actualNativeMoserInverseField_contraction_eval P α t p hp v).symm.trans (hP X v).symm))

variable {G D F N:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- The true signed original Moser field is tangent to the
actual original moment levels, by the same full-group basic
primitive and the actual original Hamiltonian equation. -/
theorem actualOriginalMoserInverseField_moment_tangent
    (C:PartialDiffeomorph Iₘ 𝓘(ℝ,F) M N ∞)
    (ψ:SmoothAction D G E M) (η₀:SymplecticForm E M) (η₁:Form F N 2)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η₀ μ) (α:Form E M 1)
    (t:ℝ) (p:M) (v:D)
    (hND:actualNativeComparisonPointRadicalZero (actualNativeComparisonAffinePencil C η₀.form η₁ t) p)
    (hΔ:∀u:E,Form.eval₂ (Form.pullback (C:M→N) η₁-η₀.form) p (ψ.fundamental v p) u=0)
    (hα:Form.eval₁ α p (ψ.fundamental v p)=0) :
    let X := actualNativeMoserInverseField (actualNativeComparisonAffinePencil C η₀.form η₁) α t p
    (mfderiv Iₘ 𝓘(ℝ,ℝ) (fun x:M↦μ x v) p:E→L[ℝ]ℝ) X=0 := by
  let P := actualNativeComparisonAffinePencil C η₀.form η₁
  let X := actualNativeMoserInverseField P α t p
  let U : E := ψ.fundamental v p
  let B : A₂ := P t p
  let Δ : Form E M 2 := Form.pullback (C:M→N) η₁-η₀.form
  have hX : Form.eval₂ (P t) p X U=0 :=
    (actualNativeMoserInverseField_contraction_eval P α t p hND U).trans (by rw [hα,neg_zero])
  have hSwitch : Form.eval₂ (P t) p U X=0 :=
    (actualRadialTwoForm_swap B X U).trans ((congrArg Neg.neg hX).trans (neg_zero))
  have hSame : Form.eval₂ (P t) p U X=Form.eval₂ η₀.form p U X := by
    change Form.eval₂ η₀.form p U X+t * Form.eval₂ Δ p U X=_
    rw [hΔ X,mul_zero,add_zero]
  exact (hμ.hamiltonian v p X).trans (hSame.symm.trans hSwitch)

end CannasHarness.Chapter28ActualNativeMoserFieldSymmetry
