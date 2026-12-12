import CannasHarness.Chapter07RelativeMoserNeighborhood
import CannasHarness.Chapter10GrayNativeAtlasRepair
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativeInverseContraction
open Ch16BanyagaPencil Ch07TwoFormNondegenerateOpen Ch07NativePencilOpen
open Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
abbrev AltOne := E [⋀^Fin 1]→L[ℝ]ℝ

/-- Actual inverse contraction exists precisely from zero radical;
the reference symplectic fibre is used only to discharge dimensions. -/
theorem contraction_invertible (wref : SymplecticForm E M) (p : M)
    (A : E [⋀^Fin 2]→L[ℝ]ℝ) (hA : radicalZero A) : A.curryLeft.IsInvertible := by
  let C := contractionEquiv wref p
  letI : FiniteDimensional ℝ (AltOne (E := E)) :=
    FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  let e := A.curryLeft.toLinearMap.linearEquivOfInjective
    ((radicalZero_iff_curry_injective A).mp hA) C.finrank_eq
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

/-- The actual ORIGINAL-sign Moser vector field. The inverse is the
native continuous-linear inverse, total by zero when singular. All
analytic claims below are on the actual open nondegenerate locus. -/
def moserField (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (t : ℝ) (p : M) : TangentSpace IE p :=
  ((show E [⋀^Fin 2]→L[ℝ]ℝ from (pencil w₀ w₁ t) p).curryLeft).inverse (-α p)

theorem contraction_equation (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (t : ℝ) (p : M) (hnd : pointNondegenerate (pencil w₀ w₁ t) p) :
    ((show E [⋀^Fin 2]→L[ℝ]ℝ from (pencil w₀ w₁ t) p).curryLeft)
      (moserField w₀ w₁ α t p)=-α p :=
  (contraction_invertible w₀ p _ hnd).self_apply_inverse (-α p)

/-- Literal Moser sign: i_X omega_t=-alpha, when d alpha=omega1-omega0. -/
theorem contraction_eval (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (t : ℝ) (p : M) (hnd : pointNondegenerate (pencil w₀ w₁ t) p) (v : E) :
    Form.eval₂ (pencil w₀ w₁ t) p (moserField w₀ w₁ α t p) v=-Form.eval₁ α p v :=
  congrArg (fun a : AltOne (E := E)=>a ![v]) (contraction_equation w₀ w₁ α t p hnd)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Whole ambient alpha fibre zero gives actual field zero on S for
EVERY real time, even off the nondegenerate locus; no fixed-flow
hypothesis is supplied. -/
theorem field_zero_on_original (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (hz : ∀ q : N,α (S.inclusion q)=0) (q : N) (t : ℝ) :
    moserField w₀ w₁ α t (S.inclusion q)=0 := by
  change ((show E [⋀^Fin 2]→L[ℝ]ℝ from (pencil w₀ w₁ t) (S.inclusion q)).curryLeft).inverse
    (-α (S.inclusion q))=0
  rw [hz q,neg_zero,map_zero]

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem chart_contraction_eval (w : Form E M 2) (p : M) (y u : E) :
    (w.inChart p y).curryLeft u=
      (((show E [⋀^Fin 2]→L[ℝ]ℝ from w ((chartAt E p).symm y)).curryLeft)
        (chartInverseDerivative (E := E) p y u)).compContinuousLinearMap (chartInverseDerivative (E := E) p y) := by
  let A : E [⋀^Fin 2]→L[ℝ]ℝ := w ((chartAt E p).symm y)
  let D : E→L[ℝ]E := chartInverseDerivative (E := E) p y
  change (A.compContinuousLinearMap D).curryLeft u=(A.curryLeft (D u)).compContinuousLinearMap D
  exact ContinuousAlternatingMap.curryLeft_compContinuousLinearMap A D u

/-- Actual chart transformation law for the canonical native inverse
field, derived from genuine inverse-chart differentials and actual
contraction equations. No supplied coordinate field is assumed. -/
theorem field_in_coordinates (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (p : M) (t : ℝ) (q : M) (hq : q∈(chartAt E p).source)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) q) :
    chartDerivative (E := E) p q (moserField w₀ w₁ α t q)=
      ((pencil w₀ w₁ t).inChart p (chartAt E p q)).curryLeft.inverse
        (-(α.inChart p (chartAt E p q))) := by
  let c := chartAt E p
  have hy : c q∈c.target := c.map_source hq
  have hnq : pointNondegenerate (pencil w₀ w₁ t) (c.symm (c q)) := by
    rw [c.left_inv hq]
    exact hnd
  have hc : radicalZero ((pencil w₀ w₁ t).inChart p (c q)) :=
    (chart_pointNondegenerate_iff _ p (c q) hy).mpr hnq
  have hinv := contraction_invertible w₀ p ((pencil w₀ w₁ t).inChart p (c q)) hc
  symm
  apply hinv.inverse_apply_eq.mpr
  rw [chart_contraction_eval]
  have hcancel : chartInverseDerivative (E := E) p (c q) (chartDerivative (E := E) p q (moserField w₀ w₁ α t q))=
      moserField w₀ w₁ α t q := chartDerivative_left_inv p hq _
  rw [hcancel,c.left_inv hq,contraction_equation w₀ w₁ α t q hnd]
  change -(α (c.symm (c q))).compContinuousLinearMap (chartInverseDerivative (E := E) p (c q))=
    (-α q).compContinuousLinearMap (chartInverseDerivative (E := E) p (c q))
  rw [c.left_inv hq]
  ext vs
  rfl

#print axioms contraction_invertible
#print axioms contraction_equation
#print axioms contraction_eval
#print axioms field_zero_on_original
#print axioms chart_contraction_eval
#print axioms field_in_coordinates
end CannasHarness.Smooth.Ch07RelativeInverseContraction
