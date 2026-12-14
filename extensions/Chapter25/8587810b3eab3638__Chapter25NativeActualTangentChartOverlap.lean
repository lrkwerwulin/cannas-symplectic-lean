import CannasHarness.Chapter25NativeTwoFormThreeWayNaturality
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Pointwise actual native overlap compatibility of the degree-two
decomposition. The chart linear maps are the literal Mathlib tangent
trivializations and their overlap map is the literal tangent derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Bundle Function Set
open scoped Manifold
namespace CannasHarness.Smooth.Ch25NativeDirectSum

variable {E M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "IM" => 𝓘(ℝ,E)
local notation "Tan" => TangentSpace IM
local notation "Triv" => trivializationAt E Tan
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W

def nativeTangentFrame (x z : M) : Tan z →L[ℝ] E :=
  (Triv x).continuousLinearMapAt ℝ z

def nativeTangentUnframe (x z : M) : E →L[ℝ] Tan z :=
  (Triv x).symmL ℝ z

private theorem nativeTangentUnframe_frame {x z : M} (hx : z ∈ (chartAt E x).source)
    (u : Tan z) : nativeTangentUnframe x z (nativeTangentFrame x z u) = u := by
  have hz : z ∈ (Triv x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  exact (Triv x).symmL_continuousLinearMapAt (R:=ℝ) hz u

theorem native_tangent_transition_derivative {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source) :
    (nativeTangentFrame y z).comp (nativeTangentUnframe x z) = tangentCoordChange IM x y z := by
  apply ContinuousLinearMap.ext
  intro u
  change (Triv y).continuousLinearMapAt ℝ z ((Triv x).symmL ℝ z u) =
    tangentCoordChange IM x y z u
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
    TangentBundle.symmL_trivializationAt_eq_core hx]
  have hx' : z ∈ (extChartAt IM x).source := by rwa [extChartAt_source]
  have hy' : z ∈ (extChartAt IM y).source := by rwa [extChartAt_source]
  exact tangentCoordChange_comp (I:=IM) ⟨⟨hx',mem_extChartAt_source z⟩,hy'⟩

def nativeInChartProjection (x z : M) (P : Tan z →L[ℝ] Tan z) : E →L[ℝ] E :=
  (nativeTangentFrame x z).comp (P.comp (nativeTangentUnframe x z))

def nativeInChartTwoForm (x z : M) (a : Tan z [⋀^Fin 2]→L[ℝ] W) : Two :=
  a.compContinuousLinearMap (nativeTangentUnframe x z)

theorem native_inChart_projection_idempotent {x z : M} (hx : z ∈ (chartAt E x).source)
    (P : Tan z →L[ℝ] Tan z) (hP : P.comp P = P) :
    (nativeInChartProjection x z P).comp (nativeInChartProjection x z P) =
      nativeInChartProjection x z P := by
  apply ContinuousLinearMap.ext
  intro v
  change nativeTangentFrame x z (P (nativeTangentUnframe x z
      (nativeTangentFrame x z (P (nativeTangentUnframe x z v))))) =
    nativeTangentFrame x z (P (nativeTangentUnframe x z v))
  rw [nativeTangentUnframe_frame hx]
  exact congrArg (nativeTangentFrame x z) (DFunLike.congr_fun hP (nativeTangentUnframe x z v))

theorem native_inChart_projection_intertwines {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source)
    (P : Tan z →L[ℝ] Tan z) :
    (tangentCoordChange IM x y z).comp (nativeInChartProjection x z P) =
      (nativeInChartProjection y z P).comp (tangentCoordChange IM x y z) := by
  rw [← native_tangent_transition_derivative hx hy]
  apply ContinuousLinearMap.ext
  intro v
  change nativeTangentFrame y z (nativeTangentUnframe x z
      (nativeTangentFrame x z (P (nativeTangentUnframe x z v)))) =
    nativeTangentFrame y z (P (nativeTangentUnframe y z
      (nativeTangentFrame y z (nativeTangentUnframe x z v))))
  rw [nativeTangentUnframe_frame hx,nativeTangentUnframe_frame hy]

theorem native_inChart_twoForm_actual_transition {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source)
    (a : Tan z [⋀^Fin 2]→L[ℝ] W) :
    nativeInChartTwoForm x z a =
      (nativeInChartTwoForm y z a).compContinuousLinearMap (tangentCoordChange IM x y z) := by
  rw [← native_tangent_transition_derivative hx hy]
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => nativeTangentUnframe x z (v i)) =
    a (fun i => nativeTangentUnframe y z (nativeTangentFrame y z (nativeTangentUnframe x z (v i))))
  exact congrArg a (funext fun i => (nativeTangentUnframe_frame hy (nativeTangentUnframe x z (v i))).symm)

theorem native_inChart_components_actual_overlap {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source)
    (P : Tan z →L[ℝ] Tan z) (a : Tan z [⋀^Fin 2]→L[ℝ] W) :
    let T := tangentCoordChange IM x y z
    let P₀ := nativeInChartProjection x z P
    let P₁ := nativeInChartProjection y z P
    let a₀ := nativeInChartTwoForm x z a
    let a₁ := nativeInChartTwoForm y z a
    vertTwoProjection P₀ a₀ = (vertTwoProjection P₁ a₁).compContinuousLinearMap T ∧
    mixedTwoProjection P₀ a₀ = (mixedTwoProjection P₁ a₁).compContinuousLinearMap T ∧
    horizTwoProjection P₀ a₀ = (horizTwoProjection P₁ a₁).compContinuousLinearMap T := by
  intro T P₀ P₁ a₀ a₁
  have ht : T.comp P₀ = P₁.comp T := native_inChart_projection_intertwines hx hy P
  have ha : a₀ = a₁.compContinuousLinearMap T := native_inChart_twoForm_actual_transition hx hy a
  exact ⟨(congrArg (vertTwoProjection P₀) ha).trans (vertTwoProjection_pullback T P₀ P₁ ht a₁),
    (congrArg (mixedTwoProjection P₀) ha).trans (mixedTwoProjection_pullback T P₀ P₁ ht a₁),
    (congrArg (horizTwoProjection P₀) ha).trans (horizTwoProjection_pullback T P₀ P₁ ht a₁)⟩

#print axioms native_tangent_transition_derivative
#print axioms native_inChart_projection_idempotent
#print axioms native_inChart_projection_intertwines
#print axioms native_inChart_twoForm_actual_transition
#print axioms native_inChart_components_actual_overlap
end CannasHarness.Smooth.Ch25NativeDirectSum
