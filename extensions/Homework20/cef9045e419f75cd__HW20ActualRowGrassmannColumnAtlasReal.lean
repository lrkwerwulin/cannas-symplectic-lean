import CannasHarness.HW20ActualRowGrassmannColumnAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The real manifold underlying the canonical column atlas is
diffeomorphic by the identity to the original verified real quotient
atlas. Distinct charted-space instances are used on the same topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))

/-- The adjoint has the genuinely real-linear, not complex-linear,
scalar law. This realizes the actual homeomorphism on the two models. -/
def actualRowGraphAdjointRealEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι (ActualRowComplementIndex ι κ) ℂ ≃L[ℝ] ActualRowGraphColumnModel ι κ where
  toFun X := Xᴴ
  invFun X := Xᴴ
  left_inv := Matrix.conjTranspose_conjTranspose
  right_inv := Matrix.conjTranspose_conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' t X := by
    change (t • X)ᴴ = t • Xᴴ
    rw [Matrix.conjTranspose_smul,star_trivial]
  continuous_toFun := continuous_id.matrix_conjTranspose
  continuous_invFun := continuous_id.matrix_conjTranspose

variable [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ

local instance originalRowOrbitCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ
local instance columnOrbitCharted : ChartedSpace V Q := actualRowColumnChartedSpace ι κ

/-- Smoothness measured in the old real structure on the source. -/
theorem actualRowColumnGraphChart_smoothFromOld (s : ActualRowColumnAtlasSpec ι κ) :
    ContMDiffOn IW IV ∞ (actualRowColumnGraphChart s) (actualRowColumnGraphChart s).source := by
  exact (actualRowGraphAdjointRealEquiv ι κ).contDiff.contMDiff.comp_contMDiffOn
    (actualRowGrassmannLocalGraphChart_smooth s.graph)

/-- The inverse takes values in the old real structure. -/
theorem actualRowColumnGraphChart_inverse_smoothToOld (s : ActualRowColumnAtlasSpec ι κ) :
    ContMDiffOn IV IW ∞ (actualRowColumnGraphChart s).symm (actualRowColumnGraphChart s).target := by
  exact (actualRowGrassmannLocalGraphChart_inverse_smooth s.graph).comp
    (actualRowGraphAdjointRealEquiv ι κ).symm.contDiff.contMDiff.contMDiffOn (fun _ hx ↦ hx)

/-- The identity from old real charts to the real structure underlying
the actual complex column atlas. The target chart is the latter's
chosen graph chart, not the former's chosen horizontal chart. -/
theorem actualRowColumnIdentity_smoothFromOld :
    ContMDiff IW IV ∞ (id : Q → Q) := by
  intro q
  let s := Classical.choose (actualRowColumnGraphChart_covers q)
  let F := actualRowColumnGraphChart s
  have hq : q ∈ F.source := Classical.choose_spec (actualRowColumnGraphChart_covers q)
  have hF : ContMDiffAt IW IV ∞ F q :=
    (actualRowColumnGraphChart_smoothFromOld s).contMDiffAt (F.open_source.mem_nhds hq)
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuousAt_id,?_⟩
  change ContMDiffAt IW IV ∞ (⇑(extChartAt IV q) ∘ id) q
  rw [extChartAt_coe,modelWithCornersSelf_coe,id_comp,comp_id]
  exact hF

theorem actualRowColumnIdentity_smoothToOld :
    ContMDiff IV IW ∞ (id : Q → Q) := by
  intro q
  let s := Classical.choose (actualRowColumnGraphChart_covers q)
  let F := actualRowColumnGraphChart s
  have hq : q ∈ F.source := Classical.choose_spec (actualRowColumnGraphChart_covers q)
  have hF : ContMDiffAt IV IW ∞ F.symm (F q) :=
    (actualRowColumnGraphChart_inverse_smoothToOld s).contMDiffAt
      (F.open_target.mem_nhds (F.map_source hq))
  apply contMDiffAt_iff_source.mpr
  rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,comp_id,id_comp]
  exact hF.contMDiffWithinAt

/-- Stock Diffeomorph with the original charts and the real charts of
the column atlas as its two distinct charted-space instances. -/
def actualRowColumnRealDiffeomorph : Q ≃ₘ⟮IW, IV⟯ Q where
  toEquiv := Equiv.refl Q
  contMDiff_toFun := actualRowColumnIdentity_smoothFromOld
  contMDiff_invFun := actualRowColumnIdentity_smoothToOld

theorem actualRowColumnRealDiffeomorph_apply (q : Q) :
    actualRowColumnRealDiffeomorph q = q := rfl

theorem actualRowColumnRealDiffeomorph_symm_apply (q : Q) :
    actualRowColumnRealDiffeomorph.symm q = q := rfl

#print axioms actualRowGraphAdjointRealEquiv
#print axioms actualRowColumnGraphChart_smoothFromOld
#print axioms actualRowColumnGraphChart_inverse_smoothToOld
#print axioms actualRowColumnIdentity_smoothFromOld
#print axioms actualRowColumnIdentity_smoothToOld
#print axioms actualRowColumnRealDiffeomorph
#print axioms actualRowColumnRealDiffeomorph_apply
#print axioms actualRowColumnRealDiffeomorph_symm_apply
end CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal
