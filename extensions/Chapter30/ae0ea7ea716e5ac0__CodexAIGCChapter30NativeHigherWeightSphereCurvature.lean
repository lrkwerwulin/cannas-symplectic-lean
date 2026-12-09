import CannasHarness.CodexAIGCChapter30NativeHigherWeightSphereMass

/-! True exterior derivative and native wedge naturality on the actual
outward unit sphere. No stated numerical coefficient is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000

noncomputable section
open scoped ContDiff Manifold Topology
open Metric
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

def sphereInclusion (m : ℕ) : Sphere m → Model (m+1) := Subtype.val

theorem sphereInclusion_smooth (m : ℕ) :
    ContMDiff (𝓡 (m*2+1)) 𝓘(ℝ,Model (m+1)) ∞ (sphereInclusion m) :=
  contMDiff_coe_sphere

theorem sphereEta_d_eq (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    (sphereEta w).exteriorDerivative =
      Form.pullback (E := SphereModel m) (sphereInclusion m) (sigma w).exteriorDerivative := by
  rw [sphereEta_eq_sigma w hw]
  exact nativeExteriorDerivative_pullback (sigma w) (sigma_smooth w) (sphereInclusion_smooth m)

variable {E M B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace F B]

/-- Literal ordinary wedge powers of a genuine 2-form, using the
normalized native wedge product, rather than a power of a coefficient. -/
def formPower (A : Form E M 2) : (k : ℕ) → Form E M (2*k)
  | 0 => nativeFunctionForm (fun _ => 1)
  | k+1 => formWedgeTwo A (formPower A k)

theorem formPullback_functionForm (f : M → B) (φ : B → ℝ) :
    Form.pullback (E := E) f (nativeFunctionForm (E := F) φ) = nativeFunctionForm (E := E) (φ ∘ f) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem formPower_pullback (f : M → B) (A : Form F B 2) (k : ℕ) :
    Form.pullback (E := E) f (formPower A k) =
      formPower (Form.pullback (E := E) f A) k := by
  induction k with
  | zero => exact formPullback_functionForm (F := F) f (fun _ => 1)
  | succ k ih =>
    rw [formPower,formPower,← formWedgeTwo_pullback,ih]

/-- The genuine top angular form on the actual sphere. Its evaluation as
a multiple of the outward form requires a separate wedge-power argument. -/
def sphereAngularTop (w : Fin (m+1) → ℤ) : Form (SphereModel m) (Sphere m) (2*m+1) :=
  nativeWedgeOne (sphereEta w) (formPower (sphereEta w).exteriorDerivative m)

theorem sphereAngularTop_pullback (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    sphereAngularTop w =
      Form.pullback (E := SphereModel m) (sphereInclusion m)
        (nativeWedgeOne (sigma w) (formPower (sigma w).exteriorDerivative m)) := by
  unfold sphereAngularTop
  rw [sphereEta_d_eq w hw, sphereEta_eq_sigma w hw, nativeWedgeOne_pullback, formPower_pullback]
  rfl

end CannasHarness.Smooth.NativeHigherWeight
