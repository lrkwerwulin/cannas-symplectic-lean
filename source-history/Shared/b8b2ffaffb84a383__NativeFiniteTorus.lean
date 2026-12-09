import CannasHarness.NativeTorusTransport

noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

/-- The actual additive torus with its product topology and operations. -/
abbrev NativeTorus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

/-- Bundles a model and an analytic additive Lie structure without changing the torus topology. -/
structure NativeTorusAtlas (n : ℕ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [realNormedSpace : NormedSpace ℝ E]
  [finiteModel : Module.Finite ℝ E]
  dimension : Module.finrank ℝ E = n
  H : Type
  [top : TopologicalSpace H]
  model : ModelWithCorners ℝ E H
  [charted : ChartedSpace H (NativeTorus n)]
  lie : LieAddGroup model ω (NativeTorus n)

private def zeroTorusHomeomorph : NativeTorus 0 ≃ₜ (Fin 0 → ℝ) where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Dimension zero is the actual empty product, not a stipulated manifold. -/
def zeroTorusAtlas : NativeTorusAtlas 0 where
  E := Fin 0 → ℝ
  dimension := Module.finrank_zero_of_subsingleton
  H := Fin 0 → ℝ
  model := 𝓘(ℝ, Fin 0 → ℝ)
  charted := pullChartedSpace zeroTorusHomeomorph
  lie := pullChartedSpace_lieAddGroup _ ω zeroTorusHomeomorph (fun _ _ => (zero_add _).symm)

attribute [local instance] unitAddCircleChartedSpace

/-- Pull the product atlas back along the actual coordinate decomposition. -/
def NativeTorusAtlas.succ {n : ℕ} (A : NativeTorusAtlas n) : NativeTorusAtlas (n + 1) := by
  letI := A.normed
  letI := A.realNormedSpace
  letI := A.finiteModel
  letI := A.top
  letI := A.charted
  letI := A.lie
  letI := unitAddCircle_analyticLieAddGroup
  let e := torusFunctionSplit (AddCircle (1 : ℝ)) n
  exact {
    E := EuclideanSpace ℝ (Fin 1) × A.E
    dimension := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, A.dimension, Nat.add_comm]
    H := ModelProd (EuclideanSpace ℝ (Fin 1)) A.H
    model := (𝓡 1).prod A.model
    charted := pullChartedSpace e
    lie := pullChartedSpace_lieAddGroup ((𝓡 1).prod A.model) ω e (torusFunctionSplit_add n)
  }

/-- Analytic Lie atlas on every finite additive torus, constructed by induction. -/
def nativeFiniteTorusAtlas : (n : ℕ) → NativeTorusAtlas n
  | 0 => zeroTorusAtlas
  | n + 1 => (nativeFiniteTorusAtlas n).succ

/-- The model vector space of the atlas is linearly homeomorphic to standard real n-space. -/
def NativeTorusAtlas.modelEquiv {n : ℕ} (A : NativeTorusAtlas n) :
    letI := A.normed
    letI := A.realNormedSpace
    A.E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
  letI := A.normed
  letI := A.realNormedSpace
  letI := A.finiteModel
  exact ContinuousLinearEquiv.ofFinrankEq (A.dimension.trans finrank_euclideanSpace_fin.symm)

end CannasHarness.NativeDelzant
