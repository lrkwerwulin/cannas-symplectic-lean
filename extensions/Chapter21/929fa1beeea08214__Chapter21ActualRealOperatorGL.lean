import CannasHarness.Chapter21ActualRealGLLieGroup
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
Cannas da Silva §21.2, PDF p136 (printed p128) b003: GL(V).
On the actual finite-dimensional real operator carrier, the stock topology
of units agrees with the topology inherited by forgetting the inverse.
The resulting native chart does not depend on an auxiliary basis.
Every basis gives the usual matrix comparison to the existing GL(n) atlas.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set Topology Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGL

open Chapter21ActualRealMatrixAdjoint Chapter21ActualRealGLLieGroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "IA" => 𝓘(ℝ,A)
local notation "IM" => 𝓘(ℝ,M)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

def operatorMatrixAlg (b : Basis ι ℝ V) : A ≃ₐ[ℝ] M :=
  (Module.End.toContinuousLinearMap V).symm.trans (LinearMap.toMatrixAlgEquiv b)

theorem operatorMatrixAlg_entry (b : Basis ι ℝ V) (F : A) (i j : ι) :
    operatorMatrixAlg b F i j = b.repr (F (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply _ _ _ _

/-- These coordinates are a continuous linear equivalence for the
actual operator norm topologies, not just a bijection of matrices. -/
def operatorMatrixCL (b : Basis ι ℝ V) : A ≃L[ℝ] M :=
  (operatorMatrixAlg b).toLinearEquiv.toContinuousLinearEquiv

def operatorMatrixUnits (b : Basis ι ℝ V) : U ≃* G :=
  Units.mapEquiv (operatorMatrixAlg b).toMulEquiv

theorem operatorMatrixUnits_val (b : Basis ι ℝ V) (g : U) :
    (operatorMatrixUnits b g).val = operatorMatrixCL b g.val := rfl

private theorem operatorMatrixUnits_symm_val (b : Basis ι ℝ V) (g : G) :
    ((operatorMatrixUnits b).symm g).val = (operatorMatrixCL b).symm g.val := rfl

/-- Continuity in both directions uses the *stock* units topology:
both value and inverse-value maps are continuous before any atlas
or subspace topology on the invertible operators is introduced. -/
def operatorMatrixUnitsHomeomorph (b : Basis ι ℝ V) : U ≃ₜ G where
  toEquiv := (operatorMatrixUnits b).toEquiv
  continuous_toFun := Units.continuous_map (f := (operatorMatrixAlg b).toMulEquiv.toMonoidHom)
    (operatorMatrixCL b).continuous
  continuous_invFun := Units.continuous_map (f := (operatorMatrixAlg b).symm.toMulEquiv.toMonoidHom)
    (operatorMatrixCL b).symm.continuous

theorem operatorUnits_val_open (b : Basis ι ℝ V) :
    IsOpenEmbedding ((↑) : U → A) := by
  let H := operatorMatrixUnitsHomeomorph b
  let L := (operatorMatrixCL b).symm.toHomeomorph
  have h : IsOpenEmbedding ((L : M → A) ∘ ((↑) : G → M) ∘ (H : U → G)) :=
    L.isOpenEmbedding.comp ((gl_matrix_open_embedding (ι := ι)).comp H.isOpenEmbedding)
  have he : ((L : M → A) ∘ ((↑) : G → M) ∘ (H : U → G)) = ((↑) : U → A) := by
    funext g
    change (operatorMatrixCL b).symm ((operatorMatrixUnits b g).val) = g.val
    rw [operatorMatrixUnits_val,ContinuousLinearEquiv.symm_apply_apply]
  rwa [he] at h

/-- The stock units topology really is the subspace operator-norm
topology; it has not been replaced with a transported matrix topology. -/
theorem operatorUnits_stockTopology_eq_induced (b : Basis ι ℝ V) :
    (inferInstance : TopologicalSpace U) =
      TopologicalSpace.induced (((↑) : U → A)) (inferInstance : TopologicalSpace A) :=
  (operatorUnits_val_open b).isEmbedding.isInducing.eq_induced

/-- The native singleton atlas is the actual forgetful value chart. -/
@[implicit_reducible]
def operatorGLChartedSpace (b : Basis ι ℝ V) : ChartedSpace A U :=
  (operatorUnits_val_open b).singletonChartedSpace

theorem operatorGLChartedSpace_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis ι ℝ V) (c : Basis κ ℝ V) :
    operatorGLChartedSpace b = operatorGLChartedSpace c :=
  rfl

theorem operatorGL_chart_value (b : Basis ι ℝ V) (g h : U) :
    letI := operatorGLChartedSpace b
    chartAt A g h = h.val :=
  rfl

theorem operatorGL_isManifold (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    IsManifold IA ∞ U :=
  (operatorUnits_val_open b).isManifold_singleton

theorem operatorGLMatrix_smooth (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IM ∞ (operatorMatrixUnits b : U → G) := by
  letI := operatorGLChartedSpace b
  apply ContMDiff.of_comp_isOpenEmbedding (gl_matrix_open_embedding (ι := ι))
  change ContMDiff IA IM ∞ ((operatorMatrixCL b : A → M) ∘ ((↑) : U → A))
  exact (operatorMatrixCL b).toContinuousLinearMap.contMDiff.comp
    (contMDiff_isOpenEmbedding (operatorUnits_val_open b))

theorem operatorGLMatrix_symm_smooth (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff IM IA ∞ ((operatorMatrixUnits b).symm : G → U) := by
  letI := operatorGLChartedSpace b
  apply ContMDiff.of_comp_isOpenEmbedding (operatorUnits_val_open b)
  change ContMDiff IM IA ∞ (((operatorMatrixCL b).symm : M → A) ∘ ((↑) : G → M))
  exact (operatorMatrixCL b).symm.toContinuousLinearMap.contMDiff.comp nativeGL_smooth_inclusion

/-- Actual smooth comparison with the exact earlier native matrix GL(n)
charts, using the multiplicative coordinate equivalence above. -/
def operatorGLMatrixDiffeomorph (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    U ≃ₘ⟮IA,IM⟯ G := by
  letI := operatorGLChartedSpace b
  exact
    { toEquiv := (operatorMatrixUnits b).toEquiv
      contMDiff_toFun := operatorGLMatrix_smooth b
      contMDiff_invFun := operatorGLMatrix_symm_smooth b }

theorem operatorGLMatrixDiffeomorph_mul (b : Basis ι ℝ V) (g h : U) :
    letI := operatorGLChartedSpace b
    operatorGLMatrixDiffeomorph b (g*h) =
      operatorGLMatrixDiffeomorph b g * operatorGLMatrixDiffeomorph b h :=
  (operatorMatrixUnits b).map_mul g h

#print axioms operatorMatrixAlg_entry
#print axioms operatorMatrixUnitsHomeomorph
#print axioms operatorUnits_val_open
#print axioms operatorUnits_stockTopology_eq_induced
#print axioms operatorGLChartedSpace_basis_independent
#print axioms operatorGL_chart_value
#print axioms operatorGL_isManifold
#print axioms operatorGLMatrixDiffeomorph
#print axioms operatorGLMatrixDiffeomorph_mul
end CannasHarness.Chapter21ActualRealOperatorGL
