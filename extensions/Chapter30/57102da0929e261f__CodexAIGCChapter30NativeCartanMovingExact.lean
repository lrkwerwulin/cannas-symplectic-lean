import CannasHarness.CodexAIGCChapter30NativeCartanHorizontal

/-! Cannas Homework 23(4a), the native smooth primitive chases up from
degree zero, on the open complement of the global fixed locus. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual even form components, indexed by half the geometric degree. -/
abbrev NativeEvenInvariantForms (a : NativeCircleAction E M) :=
  ∀ k : ℕ, nativeInvariantSmoothForms a (2*k)

/-- Adjacent component equations from d−Xι closedness, through the given degree. -/
def NativeEvenCartanEquations (a : NativeCircleAction E M) (n : ℕ)
    (α : NativeEvenInvariantForms a) : Prop :=
  ∀ k < n, invariantSmoothD (2*k) (α k) =
    invariantSmoothInsertion (2*k+1) (α (k+1))

variable {a : NativeCircleAction E M} (θ : NativeCircleConnection a)

/-- Corrected even forms: recursively subtract d(−θ∧γ) from the next component. -/
def nativeLocalizationCorrected (α : NativeEvenInvariantForms a) : NativeEvenInvariantForms a
  | 0 => α 0
  | k+1 => α (k+1) - invariantSmoothD (2*k+1)
      (-θ.invariantWedge (nativeLocalizationCorrected α k))

/-- The literal primitive candidate one degree below the next even form. -/
def nativeLocalizationCandidate (α : NativeEvenInvariantForms a) (k : ℕ) :
    nativeInvariantSmoothForms a (2*k+1) :=
  -θ.invariantWedge (nativeLocalizationCorrected θ α k)

theorem nativeLocalizationCorrected_d (α : NativeEvenInvariantForms a) (k : ℕ) :
    invariantSmoothD (2*k) (nativeLocalizationCorrected θ α k) =
    invariantSmoothD (2*k) (α k) := by
  cases k with
  | zero => rfl
  | succ k =>
    change invariantSmoothD (2*k+2) (α (k+1) -
      invariantSmoothD (2*k+1) (nativeLocalizationCandidate θ α k)) = _
    have H := _root_.map_sub (invariantSmoothD (a := a) (2*k+2)) (α (k+1))
      (invariantSmoothD (2*k+1) (nativeLocalizationCandidate θ α k))
    rw [H, invariantSmoothD_squared a]
    exact sub_zero (invariantSmoothD (2*k+2) (α (k+1)))

theorem nativeLocalizationCorrected_horizontal (α : NativeEvenInvariantForms a)
    {n : ℕ} (h : NativeEvenCartanEquations a n α) (k : ℕ) (hk : k ≤ n) :
    a.Horizontal (nativeLocalizationCorrected θ α k).val := by
  induction k with
  | zero => exact horizontal_zero_degree _
  | succ k ih =>
    have hγ := ih (Nat.le_of_succ_le hk)
    have hEq : invariantSmoothD (2*k) (nativeLocalizationCorrected θ α k) =
        invariantSmoothInsertion (2*k+1) (α (k+1)) :=
      (nativeLocalizationCorrected_d θ α k).trans (h k hk)
    have hD : a.Horizontal
        (invariantSmoothD (2*k) (nativeLocalizationCorrected θ α k)).val := by
      rw [hEq]
      exact a.insert_horizontal (α (k+1)).val
    have hi := θ.insert_d_negativeWedge (nativeLocalizationCorrected θ α k) hγ hD
    have hi' : invariantSmoothInsertion (2*k+1)
        (nativeLocalizationCorrected θ α (k+1)) = 0 := by
      change invariantSmoothInsertion (2*k+1) (α (k+1) - invariantSmoothD (2*k+1)
        (nativeLocalizationCandidate θ α k)) = 0
      have H := _root_.map_sub (invariantSmoothInsertion (a := a) (2*k+1)) (α (k+1))
        (invariantSmoothD (2*k+1) (nativeLocalizationCandidate θ α k))
      rw [H, show invariantSmoothInsertion (2*k+1)
        (invariantSmoothD (2*k+1) (nativeLocalizationCandidate θ α k)) = _ from hi, hEq, sub_self]
    exact (horizontal_iff_insert_zero _).mpr
      (congrArg Subtype.val hi' : a.insert (nativeLocalizationCorrected θ α (k+1)).val = 0)

/-- Actual finite-dimensional top exactness, without freeness of the action.
The output is a genuine smooth invariant ordinary primitive. -/
theorem nativeLocalization_top_exact [FiniteDimensional ℝ E] (n : ℕ)
    (hdim : Module.finrank ℝ E = 2*(n+1)) (hne : ∀ p, a.generator p ≠ 0)
    (α : NativeEvenInvariantForms a) (h : NativeEvenCartanEquations a (n+1) α) :
    invariantSmoothD (2*n+1) (nativeLocalizationCandidate θ α n) = α (n+1) := by
  have hγ := nativeLocalizationCorrected_horizontal θ α h (n+1) le_rfl
  have hz := nativeHorizontal_top_form_zero hdim hne _ hγ
  have hzero : nativeLocalizationCorrected θ α (n+1) = 0 := Subtype.ext hz
  change α (n+1) - invariantSmoothD (2*n+1) (nativeLocalizationCandidate θ α n) = 0 at hzero
  exact (sub_eq_zero.mp hzero).symm

namespace NativeCircleAction

variable [T2Space M] (a : NativeCircleAction E M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem moving_pullback_apply {k : ℕ} (α : Form E M k) (p : a.movingLocus) :
    Form.pullback (E := E) (Subtype.val : a.movingLocus → M) α p = α p.val := by
  change (show NativeAlt E k from α p.val).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (Subtype.val : a.movingLocus → M) p) = α p.val
  rw [nativeOpenInclusion_mfderiv]
  rfl

/-- Genuine restriction of a smooth invariant form to the moving manifold. -/
def movingRestrict {k : ℕ} (α : nativeInvariantSmoothForms a k) :
    nativeInvariantSmoothForms a.movingAction k := by
  let f : a.movingLocus → M := Subtype.val
  let β : Form E a.movingLocus k := Form.pullback (E := E) f α.val
  refine ⟨β, nativePullback_isSmooth α.val α.property.1 contMDiff_subtype_val, ?_⟩
  intro g
  funext p
  have h := congrFun (α.property.2 g) p.val
  change (show NativeAlt E k from β (a.movingAction.act g p)).compContinuousLinearMap
    (a.movingAction.translateD g p) = β p
  change (show NativeAlt E k from Form.pullback (E := E) f α.val
    (a.movingAction.act g p)).compContinuousLinearMap (a.movingAction.translateD g p) =
    Form.pullback (E := E) f α.val p
  rw [a.moving_pullback_apply, a.moving_pullback_apply,
    a.movingAction_act_val, a.movingAction_translateD]
  exact h

theorem movingRestrict_d {k : ℕ} (α : nativeInvariantSmoothForms a k) :
    invariantSmoothD k (a.movingRestrict α) =
      a.movingRestrict (invariantSmoothD k α) :=
  Subtype.ext (nativeExteriorDerivative_pullback α.val α.property.1 contMDiff_subtype_val)

theorem movingRestrict_insert {k : ℕ} (α : nativeInvariantSmoothForms a (k+1)) :
    invariantSmoothInsertion k (a.movingRestrict α) =
      a.movingRestrict (invariantSmoothInsertion k α) := by
  apply Subtype.ext
  funext p
  let f : a.movingLocus → M := Subtype.val
  change (show NativeAlt E (k+1) from Form.pullback (E := E) f α.val p).curryLeft
    (a.movingAction.generator p) = Form.pullback (E := E) f (a.insert α.val) p
  rw [a.moving_pullback_apply, a.moving_pullback_apply, a.movingAction_generator]
  rfl

theorem movingRestrict_evenCartanEquations (n : ℕ) (α : NativeEvenInvariantForms a)
    (h : NativeEvenCartanEquations a n α) :
    NativeEvenCartanEquations a.movingAction n (fun k => a.movingRestrict (α k)) := by
  intro k hk
  rw [a.movingRestrict_d, a.movingRestrict_insert, h k hk]

/-- The book's top geometric component is exact on the actual open complement,
for real invariant components with their literal Cartan closed equations. -/
theorem movingRealTop_exact [FiniteDimensional ℝ E] (g : NativeInvariantRiemannianMetric a)
    (n : ℕ) (hdim : Module.finrank ℝ E = 2*(n+1)) (α : NativeEvenInvariantForms a)
    (h : NativeEvenCartanEquations a (n+1) α) :
    ∃ β : nativeInvariantSmoothForms a.movingAction (2*n+1),
      invariantSmoothD (2*n+1) β = a.movingRestrict (α (n+1)) := by
  let A : NativeEvenInvariantForms a.movingAction := fun k => a.movingRestrict (α k)
  exact ⟨nativeLocalizationCandidate g.movingConnection A n,
    nativeLocalization_top_exact g.movingConnection n hdim a.movingAction_generator_ne_zero
      A (a.movingRestrict_evenCartanEquations (n+1) α h)⟩

/-- Dimension zero has no moving points, and every restricted zero-form vanishes. -/
theorem movingRestrict_degree_zero_dim_zero [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 0) (α : nativeInvariantSmoothForms a 0) :
    a.movingRestrict α = 0 := by
  apply Subtype.ext
  funext p
  exact (a.movingAction_generator_ne_zero p
    ((finrank_zero_iff_forall_zero.mp h) _)).elim

end NativeCircleAction
end CannasHarness.Smooth.Ch30CartanPrincipal
