import CannasHarness.Chapter28OriginalCircleBochnerChart
import CannasHarness.NativeInvariantMetric
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.TransferInstance

/-! Construct an actual isometrizing real frame for a positive bilinear
form on the ORIGINAL complex tangent plane. A private lifted carrier is
used only to choose an orthonormal basis; no original norm or atlas is
replaced. The result is a continuous linear equivalence between the
unchanged original normed complex planes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace CannasHarness.Chapter28InvariantPlaneFrame

private structure MetricPlane where
  down : ℂ
private def metricEquiv : MetricPlane ≃ ℂ :=
  ⟨MetricPlane.down,MetricPlane.mk,fun _ ↦ rfl,fun _ ↦ rfl⟩
private instance : AddCommGroup MetricPlane := metricEquiv.addCommGroup
private instance : Module ℝ MetricPlane := metricEquiv.module ℝ

/-- An actual positive symmetric bilinear form has a constructed real
orthonormal coordinate frame, stated on unchanged standard normed C. -/
theorem exists_bilinear_metric_frame (B : LinearMap.BilinForm ℝ ℂ)
    (hSym : ∀ x y, B x y = B y x) (hPos : ∀ x ≠ 0, 0 < B x x) :
    ∃ L : ℂ ≃L[ℝ] ℂ, ∀ x y : ℂ, inner ℝ (L x) (L y) = B x y := by
  let Q : InnerProductSpace.Core ℝ MetricPlane :=
    { inner := fun x y ↦ B x.down y.down
      conj_inner_symm := fun x y ↦ by simpa using hSym y.down x.down
      re_inner_nonneg := fun x ↦ by
        by_cases hx : x.down = 0
        · simp [hx]
        · exact (hPos x.down hx).le
      add_left := fun x y z ↦ by
        change B (x.down+y.down) z.down = B x.down z.down+B y.down z.down
        rw [map_add]
        rfl
      smul_left := fun x y r ↦ by
        change B (r • x.down) y.down = r * B x.down y.down
        rw [map_smul]
        rfl
      definite := fun x hx ↦ by
        have he : x.down = 0 := by
          by_contra hn
          exact (hPos x.down hn).ne' hx
        exact metricEquiv.injective he }
  have hLin : ∃ L : ℂ ≃ₗ[ℝ] ℂ, ∀ x y : ℂ, inner ℝ (L x) (L y) = B x y := by
    letI : InnerProductSpace.Core ℝ MetricPlane := Q
    letI : NormedAddCommGroup MetricPlane := Q.toNormedAddCommGroup
    letI : InnerProductSpace ℝ MetricPlane := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ MetricPlane)
    let a : MetricPlane ≃ₗ[ℝ] ℂ := metricEquiv.linearEquiv ℝ
    letI : FiniteDimensional ℝ MetricPlane := a.symm.finiteDimensional
    let b := stdOrthonormalBasis ℝ MetricPlane
    have hd : Module.finrank ℝ MetricPlane = 2 := by
      rw [LinearEquiv.finrank_eq a]
      exact Complex.finrank_real_complex
    let b₂ : OrthonormalBasis (Fin 2) ℝ MetricPlane := b.reindex (finCongr hd)
    let e : MetricPlane ≃ₗᵢ[ℝ] ℂ := b₂.repr.trans Complex.orthonormalBasisOneI.repr.symm
    let L := a.symm.trans e.toLinearEquiv
    refine ⟨L,?_⟩
    intro x y
    exact e.inner_map_map (a.symm x) (a.symm y)
  obtain ⟨L,hL⟩ := hLin
  exact ⟨L.toContinuousLinearEquiv,hL⟩

end CannasHarness.Chapter28InvariantPlaneFrame
