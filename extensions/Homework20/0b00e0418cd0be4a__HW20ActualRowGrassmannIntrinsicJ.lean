import CannasHarness.HW20ActualRowGrassmannColumnAtlasReal
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Intrinsic pointwise multiplication by i on the old real tangent
model of the original HW20(1) quotient. Any actual canonical column
chart gives the same map at every overlap point. The proof derives
complex-linearity of the true overlap derivative, not a new choice
of complex structure in each tangent. No bundle smoothness claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

noncomputable section
open Function Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

/-- Genuine differential of the column chart out of the original
real quotient atlas. -/
def actualColumnChartTangent (s : ActualRowColumnAtlasSpec ι κ) (q : Q) : W →L[ℝ] V :=
  mfderiv IW IV (actualRowColumnGraphChart s : Q → V) q

def actualColumnChartInverseTangent (s : ActualRowColumnAtlasSpec ι κ) (q : Q) : V →L[ℝ] W :=
  mfderiv IV IW ((actualRowColumnGraphChart s).symm : V → Q) (actualRowColumnGraphChart s q)

private theorem columnChart_mdifferentiable (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q ∈ (actualRowColumnGraphChart s).source) :
    MDifferentiableAt IW IV (actualRowColumnGraphChart s : Q → V) q :=
  ((actualRowColumnGraphChart_smoothFromOld s).contMDiffAt
    ((actualRowColumnGraphChart s).open_source.mem_nhds hq)).mdifferentiableAt (by simp)

private theorem columnChartInverse_mdifferentiable (s : ActualRowColumnAtlasSpec ι κ) {x : V}
    (hx : x ∈ (actualRowColumnGraphChart s).target) :
    MDifferentiableAt IV IW ((actualRowColumnGraphChart s).symm : V → Q) x :=
  ((actualRowColumnGraphChart_inverse_smoothToOld s).contMDiffAt
    ((actualRowColumnGraphChart s).open_target.mem_nhds hx)).mdifferentiableAt (by simp)

theorem actualColumnChartTangent_leftInv (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q ∈ (actualRowColumnGraphChart s).source) :
    Function.LeftInverse (actualColumnChartInverseTangent s q) (actualColumnChartTangent s q) := by
  let C := actualRowColumnGraphChart s
  have hC := columnChart_mdifferentiable s hq
  have hD := columnChartInverse_mdifferentiable s (C.map_source hq)
  have he : C.symm ∘ C =ᶠ[𝓝 q] (id : Q → Q) := by
    filter_upwards [C.open_source.mem_nhds hq] with p hp
    exact C.left_inv hp
  have hJ : (actualColumnChartInverseTangent s q).comp (actualColumnChartTangent s q) =
      ContinuousLinearMap.id ℝ W :=
    (mfderiv_comp q hD hC).symm.trans (he.mfderiv_eq.trans mfderiv_id)
  intro u
  exact congrArg (fun D : W →L[ℝ] W ↦ D u) hJ

theorem actualColumnChartTangent_rightInv (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q ∈ (actualRowColumnGraphChart s).source) :
    Function.RightInverse (actualColumnChartInverseTangent s q) (actualColumnChartTangent s q) := by
  let C := actualRowColumnGraphChart s
  have hD := columnChartInverse_mdifferentiable s (C.map_source hq)
  have hC : MDifferentiableAt IW IV (C : Q → V) (C.symm (C q)) := by
    rw [C.left_inv hq]
    exact columnChart_mdifferentiable s hq
  have he : C ∘ C.symm =ᶠ[𝓝 (C q)] (id : V → V) := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hq)] with x hx
    exact C.right_inv hx
  have hComp := mfderiv_comp (C q) hC hD
  rw [C.left_inv hq] at hComp
  have hJ : (actualColumnChartTangent s q).comp (actualColumnChartInverseTangent s q) =
      ContinuousLinearMap.id ℝ V := hComp.symm.trans (he.mfderiv_eq.trans mfderiv_id)
  intro u
  exact congrArg (fun D : V →L[ℝ] V ↦ D u) hJ

omit [DecidableEq ι] in
def actualColumnMultiplyI (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ActualRowGraphColumnModel ι κ →L[ℝ] ActualRowGraphColumnModel ι κ :=
  (Complex.I • ContinuousLinearMap.id ℂ (ActualRowGraphColumnModel ι κ)).restrictScalars ℝ

/-- Read multiplication by i in an actual column chart, using the
genuine old real tangent on both sides. -/
def actualColumnChartJ (s : ActualRowColumnAtlasSpec ι κ) (q : Q) : W →L[ℝ] W :=
  (actualColumnChartInverseTangent s q).comp
    ((actualColumnMultiplyI ι κ).comp (actualColumnChartTangent s q))

theorem actualColumnChartJ_apply (s : ActualRowColumnAtlasSpec ι κ) (q : Q) (u : W) :
    actualColumnChartJ s q u =
      actualColumnChartInverseTangent s q (Complex.I • actualColumnChartTangent s q u) := rfl

theorem actualColumnChartTangent_J (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q ∈ (actualRowColumnGraphChart s).source) (u : W) :
    actualColumnChartTangent s q (actualColumnChartJ s q u) =
      Complex.I • actualColumnChartTangent s q u := by
  rw [actualColumnChartJ_apply]
  exact actualColumnChartTangent_rightInv s hq _

/-- The genuine tangent change is complex-linear on the actual chart
transition. This is derived from the exact complex-analytic overlap,
then viewed over ℝ without assigning complex linearity to adjoint. -/
theorem actualColumnTangentTransition_complex (s t : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hs : q ∈ (actualRowColumnGraphChart s).source) (ht : q ∈ (actualRowColumnGraphChart t).source) :
    ∃ D : V →L[ℂ] V, (actualColumnChartTangent t q).comp (actualColumnChartInverseTangent s q) =
      D.restrictScalars ℝ := by
  let C := actualRowColumnGraphChart s
  let B := actualRowColumnGraphChart t
  let T := C.symm.trans B
  have hx : C q ∈ T.source := by
    refine ⟨C.map_source hs,?_⟩
    change C.symm (C q) ∈ B.source
    rwa [C.left_inv hs]
  let D := fderiv ℂ (T : V → V) (C q)
  have hD : HasFDerivAt (T : V → V) D (C q) :=
    (((actualRowColumnGraphTransition_complex s t).contDiffAt
      (T.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hDF : mfderiv IV IV (T : V → V) (C q) = D.restrictScalars ℝ :=
    (hD.restrictScalars ℝ).hasMFDerivAt.mfderiv
  have hc := columnChartInverse_mdifferentiable s (C.map_source hs)
  have hb : MDifferentiableAt IW IV (B : Q → V) (C.symm (C q)) := by
    rw [C.left_inv hs]
    exact columnChart_mdifferentiable t ht
  have hComp := mfderiv_comp (C q) hb hc
  rw [C.left_inv hs] at hComp
  exact ⟨D,hComp.symm.trans hDF⟩

theorem actualColumnChartJ_eq_on_overlap (s t : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hs : q ∈ (actualRowColumnGraphChart s).source) (ht : q ∈ (actualRowColumnGraphChart t).source) :
    actualColumnChartJ s q = actualColumnChartJ t q := by
  obtain ⟨D,hD⟩ := actualColumnTangentTransition_complex s t hs ht
  have hfun (u : V) :
      actualColumnChartTangent t q (actualColumnChartInverseTangent s q u) = D u :=
    congrArg (fun L : V →L[ℝ] V ↦ L u) hD
  apply ContinuousLinearMap.ext
  intro u
  apply (actualColumnChartTangent_leftInv t ht).injective
  calc
    _ = D (Complex.I • actualColumnChartTangent s q u) := by
      rw [actualColumnChartJ_apply]
      exact hfun _
    _ = Complex.I • D (actualColumnChartTangent s q u) := map_smul D _ _
    _ = Complex.I • actualColumnChartTangent t q u := by
      rw [← hfun (actualColumnChartTangent s q u),actualColumnChartTangent_leftInv s hs u]
    _ = _ := (actualColumnChartTangent_J t ht u).symm

/-- A global pointwise map on the actual old real tangent model, with
choice of representative chart removed by actual analytic overlaps. -/
def actualRowIntrinsicJ (q : Q) : W →L[ℝ] W :=
  actualColumnChartJ (Classical.choose (actualRowColumnGraphChart_covers q)) q

theorem actualRowIntrinsicJ_eq_chart (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q ∈ (actualRowColumnGraphChart s).source) :
    actualRowIntrinsicJ q = actualColumnChartJ s q :=
  actualColumnChartJ_eq_on_overlap _ s (Classical.choose_spec (actualRowColumnGraphChart_covers q)) hq

theorem actualRowIntrinsicJ_sq (q : Q) (u : W) :
    actualRowIntrinsicJ q (actualRowIntrinsicJ q u) = -u := by
  obtain ⟨s,hs⟩ := actualRowColumnGraphChart_covers q
  rw [actualRowIntrinsicJ_eq_chart s hs]
  apply (actualColumnChartTangent_leftInv s hs).injective
  calc
    _ = Complex.I • (Complex.I • actualColumnChartTangent s q u) := by
      rw [actualColumnChartTangent_J s hs (actualColumnChartJ s q u),actualColumnChartTangent_J s hs u]
    _ = -(actualColumnChartTangent s q u) := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]
    _ = _ := (map_neg (actualColumnChartTangent s q) u).symm

#print axioms actualColumnChartTangent_leftInv
#print axioms actualColumnChartTangent_rightInv
#print axioms actualColumnChartTangent_J
#print axioms actualColumnTangentTransition_complex
#print axioms actualColumnChartJ_eq_on_overlap
#print axioms actualRowIntrinsicJ
#print axioms actualRowIntrinsicJ_eq_chart
#print axioms actualRowIntrinsicJ_sq
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
