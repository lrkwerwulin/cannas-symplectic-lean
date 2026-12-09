import CannasHarness.CodexAIGCChapter30NativeCartanRadialSphere

/-! The verified native Cartan primitive, pulled to each shrinking
sphere, is a real polynomial-in-form-degree boundary coefficient.
The value at zero radius is exactly the signed constant coefficient. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanBoundary

section Pullback

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace F B]

theorem cartanBoundaryEven_pullback (f : M → B) (F₀ : Form F B 2)
    (α : (k : ℕ) → Form F B (2*k)) (n : ℕ) :
    Form.pullback (E := E) f (cartanBoundaryEven F₀ α n) =
      cartanBoundaryEven (Form.pullback (E := E) f F₀) (fun k => Form.pullback (E := E) f (α k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nativeTensorPullbackLinear (E := E) f
        (α (n+1) + formWedgeTwo F₀ (cartanBoundaryEven F₀ α n)) = _
    rw [_root_.map_add]
    change Form.pullback (E := E) f (α (n+1)) +
        Form.pullback (E := E) f (formWedgeTwo F₀ (cartanBoundaryEven F₀ α n)) = _
    rw [← formWedgeTwo_pullback,ih]
    rfl

theorem cartanBoundaryEven_congr (F₀ : Form E M 2) {α β : (k : ℕ) → Form E M (2*k)}
    (h : ∀ k, α k = β k) (n : ℕ) :
    cartanBoundaryEven F₀ α n = cartanBoundaryEven F₀ β n :=
  congrArg (fun Γ => cartanBoundaryEven F₀ Γ n) (funext h)

theorem cartanBoundaryEven_scalar_const (F₀ : Form E M 2) (c : ℝ) (n : ℕ) :
    cartanBoundaryEven F₀ (cartanBoundaryScalarPart (fun _ => c)) n =
      c • formPower F₀ n := by
  induction n with
  | zero =>
    funext p
    ext v
    change c = c * 1
    rw [mul_one]
  | succ n ih =>
    change (0 : Form E M (2*(n+1))) +
      formWedgeTwo F₀ (cartanBoundaryEven F₀ (cartanBoundaryScalarPart (fun _ => c)) n) =
      c • formWedgeTwo F₀ (formPower F₀ n)
    rw [zero_add,ih]
    exact (formWedgeTwoRight F₀).map_smul c (formPower F₀ n)

end Pullback

variable {m : ℕ}

abbrev AmbientEvenForms (m : ℕ) := (k : ℕ) → Form (Model (m+1)) (Model (m+1)) (2*k)

def radialEvenCoeffs (A : AmbientEvenForms m) (r : ℝ) (k : ℕ) :
    Form (SphereModel m) (Sphere m) (2*k) :=
  r^(2*k) • sphereRadialUnscaled (A k) r

def radialBoundaryForm (w : Fin (m+1) → ℤ) (A : AmbientEvenForms m) (r : ℝ) :
    Form (SphereModel m) (Sphere m) (2*m+1) :=
  -nativeWedgeOne (sphereEta w) (cartanBoundaryEven (sphereEta w).exteriorDerivative (radialEvenCoeffs A r) m)

theorem sphereRadialMoving_pullback_primitive (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) (α : NativeEvenInvariantForms (blockAction w)) :
    Form.pullback (E := SphereModel m) (sphereRadialMoving w hw hr)
      (nativeLocalizationCandidate (connection w hw) (fun k => (blockAction w).movingRestrict (α k)) m).val =
    radialBoundaryForm w (fun k => (α k).val) r := by
  let f := sphereRadialMoving w hw hr
  let A := fun k => ((blockAction w).movingRestrict (α k)).val
  rw [nativeLocalizationCandidate_boundary]
  change nativeTensorPullbackLinear (E := SphereModel m) f
    (-nativeWedgeOne (eta w) (cartanBoundaryEven (eta w).exteriorDerivative A m)) = _
  rw [LinearMap.map_neg]
  change -Form.pullback (E := SphereModel m) f
    (nativeWedgeOne (eta w) (cartanBoundaryEven (eta w).exteriorDerivative A m)) = _
  rw [nativeWedgeOne_pullback,cartanBoundaryEven_pullback,
    sphereRadialMoving_pullback_eta,sphereRadialMoving_pullback_curvature]
  unfold radialBoundaryForm
  congr 2
  apply cartanBoundaryEven_congr
  intro k
  exact sphereRadialMoving_pullback_ambient w hw hr (α k).val

def ambientZeroCoeff (A : AmbientEvenForms m) : ℝ :=
  (show NativeAlt (Model (m+1)) 0 from A 0 0) (fun i => Fin.elim0 i)

theorem radialEvenCoeffs_zero (A : AmbientEvenForms m) (k : ℕ) :
    radialEvenCoeffs A 0 k = cartanBoundaryScalarPart (fun _ => ambientZeroCoeff A) k := by
  cases k with
  | zero =>
    unfold radialEvenCoeffs
    change (1 : ℝ) • sphereRadialUnscaled (A 0) 0 = _
    rw [one_smul]
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    let z : Fin 0 → Model (m+1) := fun i => Fin.elim0 i
    have he (g : Fin 0 → Model (m+1)) : g = z := funext fun i => Fin.elim0 i
    change (show NativeAlt (Model (m+1)) 0 from A 0 (0 • q.val))
      (fun i => spherePush q (v i)) = (show NativeAlt (Model (m+1)) 0 from A 0 0) z
    rw [zero_smul,he (fun i => spherePush q (v i))]
  | succ k =>
    unfold radialEvenCoeffs
    rw [zero_pow (by omega : 2*(k+1) ≠ 0),zero_smul]
    rfl

/-- The actual boundary extension at the collapsed radius is the
negative scalar of the cocycle at the fixed point times the genuine
angular top form, with the outward sphere orientation still unchanged. -/
theorem radialBoundaryForm_zero (w : Fin (m+1) → ℤ) (A : AmbientEvenForms m) :
    radialBoundaryForm w A 0 = (-ambientZeroCoeff A) • sphereAngularTop w := by
  unfold radialBoundaryForm
  rw [cartanBoundaryEven_congr _ (radialEvenCoeffs_zero A) m,cartanBoundaryEven_scalar_const]
  let L := nativeWedgeOneRight (k := 2*m) (sphereEta w)
  change -L (ambientZeroCoeff A • _) = _
  rw [L.map_smul]
  funext q
  ext v
  let u : ℝ := (show NativeAlt (SphereModel m) (2*m+1) from sphereAngularTop w q) v
  change -(ambientZeroCoeff A * u) = (-ambientZeroCoeff A) * u
  ring

end CannasHarness.Smooth.NativeCartanBoundary
