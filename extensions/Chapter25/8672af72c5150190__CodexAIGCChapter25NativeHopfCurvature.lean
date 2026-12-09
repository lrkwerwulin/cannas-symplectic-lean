import CannasHarness.CodexAIGCChapter25NativeHopfQuadraticDerivative
import CannasHarness.CodexAIGCChapter25NativeHopfConnection

/-! Curvature of the normalized Hopf connection on the original
principal bundle and its exact descended form on the same CP¹. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

section FormOperations

variable {E F H M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The chart-based actual exterior derivative commutes with
multiplication by a real constant. -/
theorem hopfForm_exteriorDerivative_const_smul {k : ℕ} (c : ℝ) (b : Form E M k) :
    Form.exteriorDerivative (c • b) = c • Form.exteriorDerivative b := by
  have h (p : M) : Form.inChart (c • b) p = c • Form.inChart b p := by
    funext x
    ext v
    rfl
  funext p
  let e := chartAt E p
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hd : extDerivWithin (Form.inChart (c • b) p) e.target (e p) =
      c • extDerivWithin (Form.inChart b p) e.target (e p) := by
    rw [h p]
    exact extDerivWithin_smul c _ (e.open_target.uniqueDiffWithinAt
      (e.map_source (mem_chart_source E p)))
  let comp : (E [⋀^Fin (k+1)]→L[ℝ] ℝ) → E [⋀^Fin (k+1)]→L[ℝ] ℝ :=
    fun a ↦ a.compContinuousLinearMap D
  change comp (extDerivWithin (Form.inChart (c • b) p) e.target (e p)) =
    c • comp (extDerivWithin (Form.inChart b p) e.target (e p))
  refine (congrArg comp hd).trans ?_
  ext v
  rfl

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P] [ChartedSpace H P]

theorem hopfForm_pullback_const_smul {k : ℕ} (f : M → N) (c : ℝ) (b : Form F N k) :
    Form.pullback (E := E) f (c • b) = c • Form.pullback (E := E) f b := by
  funext p
  ext v
  rfl

theorem hopfForm_pullback_comp {k : ℕ} (f : M → N) (g : N → P) (b : Form H P k)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,H) g) :
    Form.pullback (E := E) (g ∘ f) b = Form.pullback (E := E) f (Form.pullback (E := F) g b) := by
  funext p
  unfold Form.pullback
  rw [mfderiv_comp p (hg (f p)) (hf p)]
  ext v
  rfl

end FormOperations

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "S₃" => ReebUnitSphere 1
local notation "V₃" => SphereModel 1
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡 3
local notation "CP₁" => HopfProjective 1
local notation "X" => HopfAffine 1

/-- For the abelian circle, the actual curvature of this connection
is its exterior derivative. It is half the outward sphere form under
the actual quadratic pullback. -/
theorem hopfConnection_curvature_outward :
    Form.exteriorDerivative hopfConnection =
      (1/2:ℝ) • Form.pullback (E := V₃) hopfSphereQuadratic hopfOutwardArea := by
  unfold hopfConnection
  rw [hopfForm_exteriorDerivative_const_smul,hopfQuadratic_pullback_outwardArea,smul_smul]
  norm_num

/-- The curvature annihilates the actual angle generator, as
required for an abelian basic curvature form. -/
theorem hopfConnection_curvature_horizontal (p : S₃) (v : TangentSpace I₃ p) :
    Form.eval₂ (Form.exteriorDerivative hopfConnection) p (hopfAngleGenerator p) v = 0 := by
  unfold hopfConnection
  rw [hopfForm_exteriorDerivative_const_smul,hopfAngleGenerator_eq_halfReeb]
  change 2 * Form.eval₂ (Form.exteriorDerivative (sphereAlpha 1)) p
    ((1/2:ℝ) • reebTangent 1 p) v = 0
  rw [sphereAlpha_extDeriv,map_smul,map_smul,real_inner_smul_left]
  have h := reebTangent_dalpha 1 p v
  rw [sphereAlpha_extDeriv] at h
  rw [h,mul_zero,mul_zero]

/-- The quarter-area form on the actual projective line, as
transported through the exact already-verified Hopf diffeomorphism.
No definitional identification with another V421 form is assumed. -/
def hopfReducedAreaOnCP : Form X CP₁ 2 :=
  (1/4:ℝ) • Form.pullback (E := X) projectiveOneSphereDiffeomorph hopfOutwardArea

theorem hopfReducedAreaOnCP_pullback :
    Form.pullback (E := V₃) (hopfProjectivization 1) hopfReducedAreaOnCP =
      Form.exteriorDerivative (sphereAlpha 1) := by
  unfold hopfReducedAreaOnCP
  rw [hopfForm_pullback_const_smul,
    ← hopfForm_pullback_comp (hopfProjectivization 1) projectiveOneSphereDiffeomorph
      hopfOutwardArea (by
        intro x
        exact (hopfProjectivization_contMDiff 1 x).mdifferentiableAt (by simp))
      (by
        intro x
        exact (projectiveOneSphereHomeomorph_smooth_both.1 x).mdifferentiableAt (by simp))]
  have he : projectiveOneSphereDiffeomorph ∘ hopfProjectivization 1 = hopfSphereQuadratic :=
    funext projectiveOneSphereDiffeomorph_proj
  rw [he,hopfQuadratic_pullback_outwardArea,smul_smul]
  norm_num

/-- Exact base curvature on the very same principal-bundle atlas. -/
theorem hopfConnection_curvature_descends :
    Form.exteriorDerivative hopfConnection =
      Form.pullback (E := V₃) (hopfProjectivization 1) ((2:ℝ) • hopfReducedAreaOnCP) := by
  unfold hopfConnection
  rw [hopfForm_exteriorDerivative_const_smul,hopfForm_pullback_const_smul,hopfReducedAreaOnCP_pullback]

end CannasHarness.Smooth.Ch25Hopf
