import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizGradedForms
import Mathlib.LinearAlgebra.Pi

/-! Real form families and their actual differential, curvature and
generator insertion. Homogeneous cochains below select a single
geometric degree at each polynomial exponent. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1800000

noncomputable section
open scoped Manifold ContDiff
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

abbrev RealFormFamily (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ∀ k : ℕ, nativeSmoothForms (E := E) (M := M) k

abbrev InvariantRealFormFamily (a : NativeCircleAction E M) :=
  ∀ k : ℕ, nativeInvariantSmoothForms a k

def realFormFamilyD : RealFormFamily E M →ₗ[ℝ] RealFormFamily E M :=
  LinearMap.pi (fun n => match n with
    | 0 => 0
    | k+1 => (nativeSmoothD k).comp (LinearMap.proj k))

theorem realFormFamilyD_squared (x : RealFormFamily E M) :
    realFormFamilyD (realFormFamilyD x) = 0 := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero =>
      change nativeSmoothD 0 0 = 0
      exact _root_.map_zero _
    | succ j =>
      apply Subtype.ext
      exact nativeExteriorDerivative_squared (x j).val (x j).property

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def realFormFamilyCurvature (curv : nativeSmoothForms (E := E) (M := M) 2) :
    RealFormFamily E M →ₗ[ℝ] RealFormFamily E M :=
  LinearMap.pi (fun n => match n with
    | 0 | 1 => 0
    | k+2 => (nativeSmoothWedgeTwo curv).comp (LinearMap.proj k))

variable {a : NativeCircleAction E M} (P : NativeCircleProjection (F := F) a B)
    (H : P.SectionsSmoothOnOpen) (θ : NativeCircleConnection a)

def realPrincipalCurvature : RealFormFamily F B →ₗ[ℝ] RealFormFamily F B :=
  realFormFamilyCurvature ⟨P.descendedCurvature θ, P.descendedCurvature_isSmooth H θ⟩

theorem realPrincipalCurvature_commutes (x : RealFormFamily F B) :
    realFormFamilyD (realPrincipalCurvature P H θ x) =
      realPrincipalCurvature P H θ (realFormFamilyD x) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero =>
      change nativeSmoothD 0 0 = 0
      exact _root_.map_zero _
    | succ j =>
      cases j with
      | zero =>
        change nativeSmoothD 1 (0 : nativeSmoothForms (E := F) (M := B) 1) =
          nativeSmoothWedgeTwo ⟨P.descendedCurvature θ, P.descendedCurvature_isSmooth H θ⟩
            (0 : nativeSmoothForms (E := F) (M := B) 0)
        rw [_root_.map_zero, _root_.map_zero]
      | succ j =>
        apply Subtype.ext
        exact nativeDescendedCurvatureWedge_d P H θ (x j).val (x j).property

def invariantSmoothD (k : ℕ) : nativeInvariantSmoothForms a k →ₗ[ℝ] nativeInvariantSmoothForms a (k+1) where
  toFun α := ⟨α.val.exteriorDerivative,
    nativeExteriorDerivative_isSmooth α.val α.property.1,
    fun g => by
      rw [← nativeExteriorDerivative_pullback α.val α.property.1 (a.translate_smooth g), α.property.2 g]⟩
  map_add' α β := Subtype.ext (nativeExteriorDerivative_add α.val β.val α.property.1 β.property.1)
  map_smul' r α := Subtype.ext (nativeExteriorDerivative_smul r α.val)

def invariantSmoothInsertion (k : ℕ) :
    nativeInvariantSmoothForms a (k+1) →ₗ[ℝ] nativeInvariantSmoothForms a k where
  toFun α := ⟨a.insert α.val, a.insert_isSmooth α.val α.property.1, a.insert_invariant α.val α.property.2⟩
  map_add' α β := by
    apply Subtype.ext
    funext p
    exact DFunLike.congr_fun (curryLeft_add
      (show NativeAlt E (k+1) from α.val p) (show NativeAlt E (k+1) from β.val p)) (a.generator p)
  map_smul' r α := by
    apply Subtype.ext
    funext p
    exact DFunLike.congr_fun (curryLeft_smul r (show NativeAlt E (k+1) from α.val p)) (a.generator p)

def invariantFamilyD : InvariantRealFormFamily a →ₗ[ℝ] InvariantRealFormFamily a :=
  LinearMap.pi (fun n => match n with
    | 0 => 0
    | k+1 => (invariantSmoothD k).comp (LinearMap.proj k))

def invariantFamilyInsertion : InvariantRealFormFamily a →ₗ[ℝ] InvariantRealFormFamily a :=
  LinearMap.pi (fun k => (invariantSmoothInsertion k).comp (LinearMap.proj (k+1)))

/-- The literal cochain differential on actual invariant form-polynomials. -/
def nativeRealCartanD : PolyCoeff (InvariantRealFormFamily a) →ₗ[ℝ] PolyCoeff (InvariantRealFormFamily a) :=
  coeffMap invariantFamilyD - mulXL.comp (coeffMap invariantFamilyInsertion)

def nativeRealSplitFamily :
    (RealFormFamily F B × RealFormFamily F B) →ₗ[ℝ] InvariantRealFormFamily a :=
  LinearMap.pi (fun n => match n with
    | 0 => (nativeSmoothSplitZeroEquiv P H).toLinearMap.comp
        ((LinearMap.proj 0).comp (LinearMap.fst _ _ _))
    | k+1 => (nativeSmoothSplitEquiv P θ H k).toLinearMap.comp
        (((LinearMap.proj (k+1)).comp (LinearMap.fst _ _ _)).prod
         ((LinearMap.proj k).comp (LinearMap.snd _ _ _))))

theorem nativeRealSplitFamily_zero (u v : RealFormFamily F B) :
    ((nativeRealSplitFamily P H θ (u,v)) 0).val = Form.pullback (E := E) P.proj (u 0).val := rfl

theorem nativeRealSplitFamily_succ (u v : RealFormFamily F B) (k : ℕ) :
    ((nativeRealSplitFamily P H θ (u,v)) (k+1)).val =
      Form.pullback (E := E) P.proj (u (k+1)).val + θ.wedge (Form.pullback P.proj (v k).val) := rfl

/-- All invariant smooth form families are genuinely identified
with the two smooth form families on the base. -/
def nativeRealSplitFamilyEquiv :
    (RealFormFamily F B × RealFormFamily F B) ≃ₗ[ℝ] InvariantRealFormFamily a := by
  apply LinearEquiv.ofBijective (nativeRealSplitFamily P H θ)
  constructor
  · intro u v hv
    apply Prod.ext
    · funext j
      cases j with
      | zero => exact (nativeSmoothSplitZeroEquiv P H).injective (congrFun hv 0)
      | succ j =>
        exact congrArg Prod.fst ((nativeSmoothSplitEquiv P θ H j).injective (congrFun hv (j+1)))
    · funext j
      exact congrArg Prod.snd ((nativeSmoothSplitEquiv P θ H j).injective (congrFun hv (j+1)))
  · intro u
    let f : RealFormFamily F B := fun n => match n with
      | 0 => (nativeSmoothSplitZeroEquiv P H).symm (u 0)
      | k+1 => ((nativeSmoothSplitEquiv P θ H k).symm (u (k+1))).1
    let g : RealFormFamily F B := fun k => ((nativeSmoothSplitEquiv P θ H k).symm (u (k+1))).2
    refine ⟨(f,g),?_⟩
    funext n
    cases n with
    | zero => exact (nativeSmoothSplitZeroEquiv P H).apply_symm_apply _
    | succ k => exact (nativeSmoothSplitEquiv P θ H k).apply_symm_apply _

end CannasHarness.Smooth.Ch30CartanPrincipal
