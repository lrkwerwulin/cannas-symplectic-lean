import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open scoped ContDiff Manifold
open VectorField
namespace CannasHarness.Smooth.HW10Actual

universe u w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace E M]

abbrev NativeField (E : Type u) (M : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] := (x : M) → TangentSpace 𝓘(ℝ,E) x

abbrev NativeEnd (E : Type u) (M : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x

def nativeAct (J : NativeEnd E M) (V : NativeField E M) : NativeField E M :=
  fun x => J x (V x)

def nativeGeneralNijenhuis (J : NativeEnd E M) (V W : NativeField E M) (p : M) :
    TangentSpace 𝓘(ℝ,E) p :=
  mlieBracket 𝓘(ℝ,E) (nativeAct J V) (nativeAct J W) p -
    J p (mlieBracket 𝓘(ℝ,E) V (nativeAct J W) p) -
    J p (mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p) -
    mlieBracket 𝓘(ℝ,E) V W p

/-- Only the two commutations actually needed at this point, not a
commutation law for all arbitrary raw fields. -/
theorem nativeGeneralNijenhuis_zero_from_two_commutations (J : NativeEnd E M)
    (V W : NativeField E M) (p : M)
    (hJ : ∀ v, J p (J p v) = -v)
    (h₁ : mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p=J p (mlieBracket 𝓘(ℝ,E) V W p))
    (h₂ : mlieBracket 𝓘(ℝ,E) (nativeAct J V) (nativeAct J W) p=
      J p (mlieBracket 𝓘(ℝ,E) V (nativeAct J W) p)) :
    nativeGeneralNijenhuis J V W p=0 := by
  rw [nativeGeneralNijenhuis,h₁,h₂,hJ]
  abel

variable [IsManifold 𝓘(ℝ,E) ∞ M]

def NativeSmoothField (V : NativeField E M) : Prop :=
  ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ (T% V)

/-- The literal smooth-field hypothesis of Homework 10.1(a).
Smooth preservation is the ordinary action of a smooth bundle endomorphism.
It suffices, more weakly, that the given second field and its J-image are smooth. -/
theorem nativeGeneralNijenhuis_zero_from_smooth_commutation (J : NativeEnd E M)
    (hJ : ∀ p v, J p (J p v)= -v)
    (hJsm : ∀ V, NativeSmoothField V → NativeSmoothField (nativeAct J V))
    (hcomm : ∀ V W, NativeSmoothField V → NativeSmoothField W → ∀ p,
      mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p=J p (mlieBracket 𝓘(ℝ,E) V W p))
    (V W : NativeField E M) (hV : NativeSmoothField V) (hW : NativeSmoothField W) (p : M) :
    nativeGeneralNijenhuis J V W p=0 :=
  nativeGeneralNijenhuis_zero_from_two_commutations J V W p (hJ p)
    (hcomm V W hV hW p) (hcomm V (nativeAct J W) hV (hJsm W hW) p)

def nativeEndTangentMap (J : NativeEnd E M) :
    TangentBundle 𝓘(ℝ,E) M → TangentBundle 𝓘(ℝ,E) M :=
  fun q => ⟨q.1,J q.1 q.2⟩

/-- The smooth-field hypothesis applied to an actual smooth fiberwise
endomorphism of the native tangent bundle. -/
theorem nativeGeneralNijenhuis_zero_of_smooth_tangent_end (J : NativeEnd E M)
    (hJ : ∀ p v, J p (J p v)= -v)
    (hJs : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ (nativeEndTangentMap J))
    (hcomm : ∀ V W, NativeSmoothField V → NativeSmoothField W → ∀ p,
      mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p=J p (mlieBracket 𝓘(ℝ,E) V W p))
    (V W : NativeField E M) (hV : NativeSmoothField V) (hW : NativeSmoothField W) (p : M) :
    nativeGeneralNijenhuis J V W p=0 := by
  apply nativeGeneralNijenhuis_zero_from_smooth_commutation J hJ _ hcomm V W hV hW p
  intro U hU
  exact hJs.comp hU

#print axioms nativeGeneralNijenhuis_zero_from_two_commutations
#print axioms nativeGeneralNijenhuis_zero_from_smooth_commutation
#print axioms nativeGeneralNijenhuis_zero_of_smooth_tangent_end
end CannasHarness.Smooth.HW10Actual
