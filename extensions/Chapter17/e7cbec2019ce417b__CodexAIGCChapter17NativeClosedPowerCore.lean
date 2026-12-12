import CannasHarness.CodexAIGCChapter30NativeCollarCouplingClosed
import CannasHarness.CodexAIGCChapter17NativePowerPermutation
import CannasHarness.CodexAIGCChapter17NativeExteriorWedgeCore
import CannasHarness.CodexAIGCChapter03NativeProductTopWedge
import CannasHarness.CodexAIGCUnnumbered17

/-! Cannas §17.2(3), PDF108:b009–010. Actual closed powers, their literal
cohomology representatives, and reduction of exactness to the top power. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section

open Module Set Equiv ContinuousAlternatingMap
open scoped BigOperators Manifold ContDiff

namespace CannasHarness.Smooth.Ch17SymplecticPowers
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17GeneralWedgeLeibniz
  Ch30LocalDHDensity Ch30CartanPrincipal

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (RealCoordinates (2*d)) Y] [IsManifold 𝓘(ℝ,RealCoordinates (2*d)) ∞ Y]
local notation "V" => RealCoordinates (2*d)

def powerFrame (n : ℕ) : Basis (Fin (2*n)) ℝ (RealCoordinates (2*n)) :=
  (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis

/-- The actual smooth form intended by the consecutive-block formula. -/
def nativePower (w : SymplecticForm V Y) (k : ℕ) : Form V Y (2*k) :=
  fun p => fiberWedgePower (powerFrame d) (w.form p) k

theorem nativePower_eval (w : SymplecticForm V Y) (k : ℕ) (p : Y) (v : Fin (2*k) → V) :
    nativePower w k p v = symplecticWedgePowerEval w k p v := by
  have h := powTwo_mul_fiberWedgePower_eval (powerFrame d) (w.form p) k v
  change (2 : ℝ)^k * nativePower w k p v = _ at h
  have hs : (∑ σ : Perm (Fin (2*k)), Perm.sign σ • powerPairProduct (w.form p) k v σ) =
      ∑ σ : Perm (Fin (2*k)), ((↑(Perm.sign σ) : ℤ) : ℝ) *
        ∏ i : Fin k, Form.eval₂ w.form p
          (v (σ ⟨2*i.val, by omega⟩)) (v (σ ⟨2*i.val+1, by omega⟩)) := by
    simp only [powerPairProduct, Form.eval₂, Units.smul_def, zsmul_eq_mul]
    apply Fintype.sum_equiv (Equiv.refl _)
    intro σ
    simp only [Equiv.refl_apply]
    congr 1
  rw [hs] at h
  rw [symplecticWedgePowerEval, ← h]
  field_simp

theorem nativePower_zero_eval (w : SymplecticForm V Y) (p : Y) (v : Fin 0 → V) :
    nativePower w 0 p v = 1 := rfl

private theorem nativePower_zero_inChart (w : SymplecticForm V Y) (p : Y) :
    Form.inChart (nativePower w 0) p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem nativePower_succ (w : SymplecticForm V Y) (k : ℕ) :
    nativePower w (k+1) = formWedge (powerFrame d) (nativePower w k) w.form := rfl

theorem nativePower_isSmooth (w : SymplecticForm V Y) (k : ℕ) :
    (nativePower w k).IsSmooth := by
  induction k with
  | zero =>
    intro p
    rw [nativePower_zero_inChart]
    exact contDiffOn_const
  | succ k ih =>
    rw [nativePower_succ]
    exact formWedge_isSmooth _ _ _ ih w.isSymplectic.1

omit [IsManifold 𝓘(ℝ,V) ∞ Y] in
theorem formWedgeTo_zero_left {k l q : ℕ} (h : k+l=q) (B : Form V Y l) :
    formWedgeTo (powerFrame d) h (0 : Form V Y k) B = 0 := by
  subst q
  funext p
  exact map_zero ((wedgeCAMCLM (powerFrame d)).flip (B p))

omit [IsManifold 𝓘(ℝ,V) ∞ Y] in
theorem formWedgeTo_zero_right {k l q : ℕ} (h : k+l=q) (A : Form V Y k) :
    formWedgeTo (powerFrame d) h A (0 : Form V Y l) = 0 := by
  subst q
  funext p
  exact map_zero (wedgeCAMCLM (powerFrame d) (A p))

theorem nativePower_exteriorDerivative_eq_zero (w : SymplecticForm V Y) (k : ℕ) :
    (nativePower w k).exteriorDerivative = 0 := by
  induction k with
  | zero =>
    apply form_eq_of_inChart
    intro p y hy
    rw [nativeExteriorDerivative_inChart _ (nativePower_isSmooth w 0) p hy,
      nativePower_zero_inChart, nativeInChart_zero]
    simp only [extDerivWithin]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ k ih =>
    rw [nativePower_succ, formExteriorDerivative_wedge _ _ _
      (nativePower_isSmooth w k) w.isSymplectic.1, ih,
      Ch30NativeMoser.nativeForm_exteriorDerivative_zero_of_closed _ w.isSymplectic.2.1,
      formWedgeTo_zero_left, formWedgeTo_zero_right, smul_zero, add_zero]

/-- The unscaled top power is a genuine nowhere-zero tensor, including d=0. -/
theorem nativePower_top_ne_zero (w : SymplecticForm V Y) (p : Y) :
    nativePower w d p ≠ 0 :=
  Ch03Product.fiberWedgePower_top_ne_zero (powerFrame d) (w.form p) (w.isSymplectic.2.2 p)


end CannasHarness.Smooth.Ch17SymplecticPowers
