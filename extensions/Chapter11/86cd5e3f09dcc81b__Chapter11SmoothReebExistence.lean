import CannasHarness.Chapter11NativeReebConstruction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Genuine native smooth Reeb field: exact existence and uniqueness

Cannas §11.1 print63/PDF71:b004-b005. Smoothness of the constructed
intrinsic tangent section is derived using the actual inverse-chart
tangent maps. No metric, partition, local frame, or smoothness premise
is supplied. The final theorem inhabits the unchanged archived type.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SmoothReebExistence
open Ch10GrayNativeAtlasRepair Ch11NativeReebConstruction
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Native tangent-section smoothness from actual pushed-forward
chart coefficients. This reconstructs the section using real inverse
chart tangent maps rather than postulating a bundle-chart criterion. -/
theorem section_smooth_of_coefficients
    (V : (x : M) → TangentSpace IE x)
    (hV : ∀ p : M, ContDiffOn ℝ ∞ (fun y : E =>
      chartDerivative p ((chartAt E p).symm y) (V ((chartAt E p).symm y)))
      (chartAt E p).target) :
    ContMDiff IE 𝓘(ℝ,E).tangent ∞
      (fun x : M => (⟨x,V x⟩ : TangentBundle IE M)) := by
  intro x
  let e := chartAt E x
  let g : E → E := fun y => chartDerivative x (e.symm y) (V (e.symm y))
  have hx : x ∈ e.source := mem_chart_source E x
  have hy : e x ∈ e.target := e.map_source hx
  have hE : ContMDiffAt IE IE ∞ e x :=
    (contMDiffOn_chart (I := IE) (x := x) x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hG : ContDiffAt ℝ ∞ g (e x) :=
    (hV x).contDiffAt (e.open_target.mem_nhds hy)
  have hB : ContMDiffAt IE IE ∞ (fun z : M => g (e z)) x :=
    hG.contMDiffAt.comp x hE
  let Q (z : M) : TangentBundle IE E := ⟨e z,g (e z)⟩
  have hQ : ContMDiffAt IE 𝓘(ℝ,E).tangent ∞ Q x := by
    change ContMDiffAt IE 𝓘(ℝ,E).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm ∘
        fun z : M => (e z,g (e z))) x
    apply (tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).symm.contMDiffAt.comp x
    rw [← modelWithCornersSelf_prod]
    exact hE.prodMk_space hB
  have hInv : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hT := hInv.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_target.uniqueMDiffOn
  have hOpen : IsOpen ((TotalSpace.proj : TangentBundle IE E → E) ⁻¹' e.target) :=
    e.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace IE (M := E)))
  have hTA : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E).tangent ∞
      (tangentMapWithin IE IE e.symm e.target) (Q x) :=
    (hT (Q x) hy).contMDiffAt (hOpen.mem_nhds hy)
  apply (hTA.comp x hQ).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  have hez : e z ∈ e.target := e.map_source hz
  have hsm : MDifferentiableAt IE IE e.symm (e z) :=
    ((hInv (e z) hez).contMDiffAt (e.open_target.mem_nhds hez)).mdifferentiableAt (by simp)
  have hd : mfderivWithin IE IE e.symm e.target (e z) = mfderiv IE IE e.symm (e z) :=
    mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffWithinAt hez) hsm
  change (⟨z,V z⟩ : TangentBundle IE M) =
    ⟨e.symm (e z),mfderivWithin IE IE e.symm e.target (e z) (g (e z))⟩
  rw [hd]
  change (⟨z,V z⟩ : TangentBundle IE M) =
    ⟨e.symm (e z),chartInverseDerivative x (e z)
      (chartDerivative x (e.symm (e z)) (show E from V (e.symm (e z))))⟩
  rw [e.left_inv hz,chartDerivative_left_inv x hz]

variable [FiniteDimensional ℝ E]

/-- The uniquely normalized intrinsic section is genuinely smooth
into the native tangent bundle on the original manifold. -/
theorem nativeReeb_smooth (α : Form E M 1) (hα : α.IsContactForm) :
    ContMDiff IE 𝓘(ℝ,E).tangent ∞
      (fun x : M => (⟨x,nativeReeb α hα x⟩ : TangentBundle IE M)) :=
  section_smooth_of_coefficients (nativeReeb α hα) (coefficients_contDiffOn α hα)

/-- The actual constructed smooth field, not a proposition-shaped
smoothness placeholder. -/
def reebField (α : Form E M 1) (hα : α.IsContactForm) : SmoothVectorField E M :=
  ⟨nativeReeb α hα,nativeReeb_smooth α hα⟩

theorem reebField_isReeb (α : Form E M 1) (hα : α.IsContactForm) :
    IsReebVectorField α (reebField α hα) :=
  nativeReeb_solves α hα

/-- Exact unchanged original §11.1 existence-and-uniqueness claim.
No additional compactness, metric, trivialization or smooth-choice
hypothesis is introduced. -/
theorem reeb_exists_unique (α : Form E M 1) : reebExistenceUniquenessStatement α := by
  intro hα
  refine ⟨reebField α hα,reebField_isReeb α hα,?_⟩
  intro S hS
  have he : S.atPoint = (reebField α hα).atPoint := by
    funext p
    exact reeb_atPoint_unique α hα p (hS p) (reebField_isReeb α hα p)
  cases S
  cases he
  rfl

#print axioms section_smooth_of_coefficients
#print axioms nativeReeb_smooth
#print axioms reeb_exists_unique
end CannasHarness.Smooth.Ch11SmoothReebExistence
