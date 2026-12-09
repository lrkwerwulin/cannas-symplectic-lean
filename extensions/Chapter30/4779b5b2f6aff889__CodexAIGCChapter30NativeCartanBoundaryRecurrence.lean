import CannasHarness.CodexAIGCChapter30NativeSphereConnectionIntegral

/-! The actual negative primitive from the moving-locus construction
has a simple boundary coefficient: all the second copies of the
normalized connection disappear after the outer wedge. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanBoundary

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem nativeWedgeOne_square_zero {k : ℕ} (A : Form E M 1) (B : Form E M k) :
    nativeWedgeOne A (nativeWedgeOne A B) = 0 := by
  funext p
  let a := nativeOneCovector (show NativeAlt E 1 from A p)
  let T : NativeAlt E (k+2) := wedgeCovector a (wedgeCovector a (B p))
  change T = 0
  have h : T = -T := wedgeCovector_swap a a (B p)
  ext v
  have he := DFunLike.congr_fun h v
  rw [ContinuousAlternatingMap.neg_apply] at he
  change T v = 0
  linarith

/-- The boundary coefficient Horner recurrence:
the zeroth value is the real scalar component, and the next term is
the new even component plus actual curvature wedged with the previous value. -/
def cartanBoundaryEven (F : Form E M 2) (α : (k : ℕ) → Form E M (2*k)) :
    (k : ℕ) → Form E M (2*k)
  | 0 => α 0
  | k+1 => α (k+1) + formWedgeTwo F (cartanBoundaryEven F α k)

/-- The degree-zero component embedded in the recurrence on its own. -/
def cartanBoundaryScalarPart (f : M → ℝ) : (k : ℕ) → Form E M (2*k)
  | 0 => nativeFunctionForm f
  | _+1 => 0

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
  {a : NativeCircleAction E M}

/-- The signed boundary primitive is an actual equality of native
forms. No closedness of the Cartan cocycle is needed for this algebraic
identity; the existing closedness theorem says this candidate is a
primitive of the top component on the moving locus. -/
theorem nativeLocalizationCandidate_boundary (θ : NativeCircleConnection a)
    (α : NativeEvenInvariantForms a) (n : ℕ) :
    (nativeLocalizationCandidate θ α n).val =
      -nativeWedgeOne θ.oneForm
        (cartanBoundaryEven θ.oneForm.exteriorDerivative (fun k => (α k).val) n) := by
  let F := θ.oneForm.exteriorDerivative
  let Γ := nativeLocalizationCorrected θ α
  let W := cartanBoundaryEven F (fun k => (α k).val)
  change -nativeWedgeOne θ.oneForm (Γ n).val = -nativeWedgeOne θ.oneForm (W n)
  congr 1
  induction n with
  | zero => rfl
  | succ k ih =>
    let A := θ.oneForm
    let C := (Γ k).val
    let d := invariantSmoothD (a := a) (2*k+1)
    have hD : (Γ (k+1)).val = (α (k+1)).val + (nativeWedgeOne A C).exteriorDerivative := by
      have he := congrArg (fun q : nativeInvariantSmoothForms a (2*k+2) => q.val)
        (d.map_neg (θ.invariantWedge (Γ k)))
      calc
        _ = (α (k+1)).val - (d (-θ.invariantWedge (Γ k))).val := rfl
        _ = _ := by
          rw [he]
          change (α (k+1)).val - -(nativeWedgeOne A C).exteriorDerivative = _
          rw [sub_neg_eq_add]
    rw [hD,nativeWedgeOne_exteriorDerivative A C θ.smooth (Γ k).property.1]
    have hsplit (X Y : Form E M (2*(k+1))) :
        nativeWedgeOne A (X+Y) = nativeWedgeOne A X + nativeWedgeOne A Y :=
      (nativeWedgeOneRight A).map_add X Y
    have hsub (X Y : Form E M (2*(k+1))) :
        nativeWedgeOne A (X-Y) = nativeWedgeOne A X - nativeWedgeOne A Y :=
      (nativeWedgeOneRight A).map_sub X Y
    change nativeWedgeOne A ((α (k+1)).val + (formWedgeTwo F C -
        nativeWedgeOne A C.exteriorDerivative)) =
      nativeWedgeOne A ((α (k+1)).val + formWedgeTwo F (W k))
    rw [hsplit,hsub,nativeWedgeOne_square_zero,sub_zero,hsplit,
      ← formWedgeTwo_commute_covector,← formWedgeTwo_commute_covector]
    rw [ih]

end CannasHarness.Smooth.NativeCartanBoundary
