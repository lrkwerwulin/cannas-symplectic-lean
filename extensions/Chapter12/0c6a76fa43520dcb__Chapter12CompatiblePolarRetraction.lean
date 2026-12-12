import CannasHarness.Chapter13AlmostSymplecticComplete

/-! # The canonical polar construction fixes an already compatible structure
This is a new reproducible proof of the endpoint step in Cannas
Proposition 12.8 (print p71/PDF79 b003–004). It applies to the actual
smooth nondegenerate two-form and native tangent metric. No closedness,
root selection, or additional orthogonality is assumed. Historical
BookProp12_8 acceptance is not new coverage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch12CompatiblePolarRetraction
open Ch13AlmostSymplecticComplete Ch13AlmostSymplecticNativeFiber Ch13RawTwoFormPairing
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
/-- Equality is determined by the actual tangent operators. -/
theorem complex_eq_of_endomorphism {J K : AlmostComplexStructure E M}
    (h : J.endomorphism = K.endomorphism) : J = K := by
  cases J
  cases K
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
/-- Compatibility itself gives the exact unpolarized factorization. -/
theorem compatible_metric_factorization (w : Form E M 2)
    (J : AlmostComplexStructure E M) (g : SmoothRiemannianMetric E M)
    (hg : ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v))
    (q : M) (u v : TangentSpace IE q) :
    (g.metric q).bilinear (J.endomorphism q u) v = Form.eval₂ w q u v := by
  let B := asBilinear (show TwoForm E from w q)
  have hB (a b : E) : B a b = Form.eval₂ w q a b := asBilinear_apply _ _ _
  have hEq (a b : E) : (g.metric q).bilinear a b = B a (J.endomorphism q b) :=
    (hg q a b).trans (hB a (J.endomorphism q b)).symm
  calc
    (g.metric q).bilinear (J.endomorphism q u) v =
        (g.metric q).bilinear v (J.endomorphism q u) := (g.metric q).symmetric _ _
    _ = B v (J.endomorphism q (J.endomorphism q u)) := hEq _ _
    _ = -B v u := by rw [J.square_neg, map_neg]
    _ = B u v := by
      rw [hB,hB]
      exact (twoForm_swap (show TwoForm E from w q) u v).symm
    _ = Form.eval₂ w q u v := hB _ _

omit [FiniteDimensional ℝ E] in
/-- The existing compatible metric makes J an orthogonal factor, with
positive self-adjoint factor exactly the identity. -/
theorem compatible_fiberPolar (w : Form E M 2)
    (J : AlmostComplexStructure E M) (g : SmoothRiemannianMetric E M)
    (hg : ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v)) (q : M) :
    FiberPolar w g q (J.endomorphism q) (ContinuousLinearMap.id ℝ E) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    exact (compatible_metric_factorization w J g hg q u (J.endomorphism q v)).trans
      (hg q u v).symm
  · intro u v
    rfl
  · intro u hu
    exact (g.metric q).positive u hu
  · intro u v
    exact compatible_metric_factorization w J g hg q u v

/-- The actual canonical native polar operator is a retraction onto
the compatible locus, not merely another compatible structure. -/
theorem nativePolarJ_of_compatible (w : Form E M 2) (hN : w.IsNondegenerate)
    (J : AlmostComplexStructure E M) (g : SmoothRiemannianMetric E M)
    (hg : ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v)) :
    nativePolarJ w g = J.endomorphism := by
  funext q
  exact (nativePolarJ_eq_of_fiberPolar w hN g q (J.endomorphism q)
    (ContinuousLinearMap.id ℝ E) (compatible_fiberPolar w J g hg q)).symm

variable [T2Space M]

/-- Equality holds in the original smooth structure carrier. -/
theorem nativePolarComplex_of_compatible (w : Form E M 2)
    (hw : w.IsSmooth) (hN : w.IsNondegenerate) (J : AlmostComplexStructure E M)
    (g : SmoothRiemannianMetric E M)
    (hg : ∀ (q : M) (u v : TangentSpace IE q),
      (g.metric q).bilinear u v = Form.eval₂ w q u (J.endomorphism q v)) :
    nativePolarComplex w hw hN g = J := by
  apply complex_eq_of_endomorphism
  exact nativePolarJ_of_compatible w hN J g hg

end CannasHarness.Smooth.Ch12CompatiblePolarRetraction
