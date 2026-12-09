import CannasHarness.CodexAIGCChapter30NativeFixedTangentUnitarization

/-! Orientation-sensitive linear conjugacy for actual fixed-point
representations, with no isometry assumption on the original model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6700000

noncomputable section
open scoped ContDiff Manifold Topology InnerProductSpace
open Module Set Filter
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {a : NativeCircleAction E M} {p : M} {n : ℕ}
  (b₀ : Basis (Fin n × Fin 2) ℝ E)

/-- A genuine invertible model conjugacy with positive Jacobian in
the original chosen reference frame and with the literal signed
nonzero integer weight action. -/
structure NativeOrientedWeightedLinearModel (a : NativeCircleAction E M) (p : M)
    (b₀ : Basis (Fin n × Fin 2) ℝ E) where
  coordinate : E ≃L[ℝ] Model n
  weight : Fin n → ℤ
  weight_nonzero : ∀ i, weight i ≠ 0
  equivariant : ∀ g v, coordinate (a.translateD g p v) = blockRotate weight g (coordinate v)
  det_pos : 0 < LinearMap.det ((coordinate.trans (nativeWeightedReference b₀)).toLinearEquiv :
    E →ₗ[ℝ] E)

/-- The literal fixed representation is unitarized using its genuine
Haar mean, then classified in the conjugate space. The total
conjugacy is orientation-correct in the original atlas, not merely
with respect to the auxiliary metric. -/
theorem exists_nativeOrientedWeightedLinearModel (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p) (j : Fin n) :
    Nonempty (NativeOrientedWeightedLinearModel a p b₀) := by
  obtain ⟨T,hT⟩ := exists_tangentHaarInnerFactor hp
  let q := conjugatedFixedTangentAction hp T
  have hzero : (0 : E) ∈ q.fixedLocus := by
    intro g
    change T (a.translateD g p (T.symm 0)) = 0
    simp only [map_zero]
  have hbot := (native_circleFixed_isolated_iff_no_fixed_tangent a hp).mp hi
  have hqi : ∀ᶠ v in 𝓝 (0:E), v ∈ q.fixedLocus → v = 0 := by
    apply Eventually.of_forall
    intro v hv
    have he : T.symm v ∈ circleCommonFixedTangent a p := by
      rw [mem_circleCommonFixedTangent]
      intro g
      have hg := hv g
      change T (a.translateD g p (T.symm v)) = v at hg
      exact T.apply_eq_iff_eq_symm_apply.mp hg
    rw [hbot,Submodule.mem_bot] at he
    exact T.symm.injective (he.trans (map_zero T.symm).symm)
  have horth : ∀ (g : Circle) (v w : E),
      ⟪q.translateD g (0:E) v,q.translateD g (0:E) w⟫_ℝ = ⟪v,w⟫_ℝ :=
    conjugatedFixedTangent_orthogonal hp T hT
  let b₁ := b₀.map T.toLinearEquiv
  obtain ⟨B,hB⟩ := exists_orientedNativeSignedWeightBasis hzero hqi horth j b₁
  let L := T.trans B.coordinates
  refine ⟨⟨L,B.weights,B.nonzero,?_,?_⟩⟩
  · intro g v
    have He := B.coordinates_equivariant hzero horth g (T v)
    have U := conjugatedFixedTangent_translateD hp T g (0:E) (T v)
    change q.translateD g 0 (T v) = T (a.translateD g p (T.symm (T v))) at U
    rw [T.symm_apply_apply] at U
    rw [U] at He
    exact He
  · let B₀ := B.basis.toBasis.map T.symm.toLinearEquiv
    let D := (L.trans (nativeWeightedReference b₀)).toLinearEquiv
    have hb : B₀.map D = b₀ := by
      apply DFunLike.ext
      intro k
      change nativeWeightedReference b₀ (B.coordinates (T (T.symm (B.basis k)))) = b₀ k
      rw [T.apply_symm_apply,show B.coordinates (B.basis k) =
        EuclideanSpace.single k (1:ℝ) from B.basis.repr_self k]
      exact nativeWeightedReference_single b₀ k
    have hback : b₁.map T.symm.toLinearEquiv = b₀ := by
      apply DFunLike.ext
      intro k
      exact T.symm_apply_apply (b₀ k)
    have hh : B₀.orientation = b₀.orientation := by
      change (B.basis.toBasis.map T.symm.toLinearEquiv).orientation = b₀.orientation
      rw [Basis.orientation_map,hB,← Basis.orientation_map,hback]
    apply (Basis.orientation_comp_linearEquiv_eq_iff_det_pos B₀ D).1
    rw [hb,hh]

end CannasHarness.Smooth.NativeCartanExcision
