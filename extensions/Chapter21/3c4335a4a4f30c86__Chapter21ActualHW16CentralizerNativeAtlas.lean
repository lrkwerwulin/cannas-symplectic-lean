import CannasHarness.Chapter21ActualHW16CentralizerCayleyChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Translated smooth charts with the actual closed subgroup topology
and its literal matrix multiplication. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)
local notation "I[" ξ "]" => 𝓘(ℝ,K[ξ])

/-- Literal subgroup multiplication, already continuous in the original
ambient matrix topology. -/
def stabilizerLeftTranslate {ξ : H} (A : S[ξ]) : S[ξ] ≃ₜ S[ξ] where
  toFun := fun B => A*B
  invFun := fun B => A⁻¹*B
  left_inv := by intro B; simp
  right_inv := by intro B; simp
  continuous_toFun := by
    apply (stabilizerMatrix_inducing ξ).continuous_iff.mpr
    change Continuous (fun B : S[ξ] => stabilizerMatrix A * stabilizerMatrix B)
    exact continuous_const.mul (stabilizerMatrix_continuous ξ)
  continuous_invFun := by
    apply (stabilizerMatrix_inducing ξ).continuous_iff.mpr
    change Continuous (fun B : S[ξ] => stabilizerMatrix A⁻¹ * stabilizerMatrix B)
    exact continuous_const.mul (stabilizerMatrix_continuous ξ)

def stabilizerTranslatedCayley {ξ : H} (A : S[ξ]) : OpenPartialHomeomorph S[ξ] K[ξ] :=
  (stabilizerLeftTranslate A).symm.toOpenPartialHomeomorph.trans
    (actualStabilizerIdentityCayley ξ)

theorem stabilizerTranslatedCayley_apply {ξ : H} (A B : S[ξ]) :
    stabilizerTranslatedCayley A B = actualStabilizerIdentityCayley ξ (A⁻¹*B) := rfl

theorem stabilizerTranslatedCayley_symm {ξ : H} (A : S[ξ]) (X : K[ξ]) :
    (stabilizerTranslatedCayley A).symm X = A*(actualStabilizerIdentityCayley ξ).symm X := rfl

theorem stabilizerTranslatedCayley_source {ξ : H} (A B : S[ξ]) :
    B ∈ (stabilizerTranslatedCayley A).source ↔
      IsUnit (stabilizerMatrix (A⁻¹*B)+1) := by
  simp [stabilizerTranslatedCayley,stabilizerLeftTranslate,actualStabilizerIdentityCayley,
    stabilizerCayleySource]

theorem stabilizerTranslatedCayley_target {ξ : H} (A : S[ξ]) :
    (stabilizerTranslatedCayley A).target = (actualStabilizerIdentityCayley ξ).target := by
  simp [stabilizerTranslatedCayley]

theorem stabilizerTranslatedCayley_center {ξ : H} (A : S[ξ]) :
    A ∈ (stabilizerTranslatedCayley A).source ∧ stabilizerTranslatedCayley A A = 0 := by
  rw [stabilizerTranslatedCayley_source,stabilizerTranslatedCayley_apply,inv_mul_cancel]
  exact actualStabilizerIdentityCayley_one ξ

theorem stabilizerTranslatedCayley_read {ξ : H} (A B : S[ξ])
    (hB : B ∈ (stabilizerTranslatedCayley A).source) :
    stabilizerTranslatedCayley A B =
      stabilizerCayleyAmbientRead ξ (stabilizerMatrix A⁻¹ * stabilizerMatrix B) :=
  actualStabilizerIdentityCayley_read ξ (A⁻¹*B) ((stabilizerTranslatedCayley_source A B).mp hB)

theorem stabilizerTranslatedCayley_inverse_smoothAt {ξ : H} (A : S[ξ]) (X : K[ξ])
    (hX : X ∈ (stabilizerTranslatedCayley A).target) :
    ContDiffAt ℝ ∞ (fun Y : K[ξ] => stabilizerMatrix ((stabilizerTranslatedCayley A).symm Y)) X := by
  rw [stabilizerTranslatedCayley_target] at hX
  change ContDiffAt ℝ ∞ (fun Y : K[ξ] =>
    stabilizerMatrix A * stabilizerMatrix ((actualStabilizerIdentityCayley ξ).symm Y)) X
  exact contDiffAt_const.mul (actualStabilizerCayley_inverse_smoothAt ξ X hX)

theorem stabilizerCayley_transition_smooth {ξ : H} (A B : S[ξ]) :
    ContDiffOn ℝ ∞ ((stabilizerTranslatedCayley A).symm.trans (stabilizerTranslatedCayley B))
      ((stabilizerTranslatedCayley A).symm.trans (stabilizerTranslatedCayley B)).source := by
  let e := (stabilizerTranslatedCayley A).symm.trans (stabilizerTranslatedCayley B)
  let Z := fun X : K[ξ] => stabilizerMatrix B⁻¹ *
    stabilizerMatrix ((stabilizerTranslatedCayley A).symm X)
  have hh (X : K[ξ]) (hX : X ∈ e.source) :
      X ∈ (stabilizerTranslatedCayley A).target ∧
        (stabilizerTranslatedCayley A).symm X ∈ (stabilizerTranslatedCayley B).source := by
    rw [OpenPartialHomeomorph.trans_source] at hX
    exact hX
  have hs : ContDiffOn ℝ ∞ (stabilizerCayleyAmbientRead ξ ∘ Z) e.source := by
    intro X hX
    have hZ : ContDiffAt ℝ ∞ Z X := contDiffAt_const.mul
      (stabilizerTranslatedCayley_inverse_smoothAt A X (hh X hX).1)
    have hU : IsUnit (Z X+1) :=
      (stabilizerTranslatedCayley_source B _).mp (hh X hX).2
    exact ((stabilizerCayleyAmbientRead_smoothAt ξ _ hU).comp X hZ).contDiffWithinAt
  exact hs.congr fun X hX => stabilizerTranslatedCayley_read B _ (hh X hX).2

@[implicit_reducible] def actualStabilizerAtlas (ξ : H) : ChartedSpace K[ξ] S[ξ] where
  atlas := Set.range stabilizerTranslatedCayley
  chartAt := stabilizerTranslatedCayley
  mem_chart_source A := (stabilizerTranslatedCayley_center A).1
  chart_mem_atlas A := Set.mem_range_self A

theorem actualStabilizerManifold (ξ : H) :
    letI : ChartedSpace K[ξ] S[ξ] := actualStabilizerAtlas ξ
    IsManifold I[ξ] ∞ S[ξ] := by
  letI : ChartedSpace K[ξ] S[ξ] := actualStabilizerAtlas ξ
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (stabilizerTranslatedCayley (ξ := ξ)) at he
  change e' ∈ Set.range (stabilizerTranslatedCayley (ξ := ξ)) at he'
  obtain ⟨A,rfl⟩ := he
  obtain ⟨B,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id,Set.range_id,Set.inter_univ]
    using stabilizerCayley_transition_smooth A B

#print axioms stabilizerLeftTranslate
#print axioms stabilizerCayley_transition_smooth
#print axioms actualStabilizerAtlas
#print axioms actualStabilizerManifold

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer
