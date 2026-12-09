import CannasHarness.CodexAIGCUnnumbered29LevelProduct

/-! # Equivariance of the local topological product at a Delzant vertex
Cannas da Silva, physical PDF 189:b008 (the local equivariant product). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
variable (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
local notation "U₀" => ch29NonzeroPhasePatch v bounds face

/-- The genuine diagonal action, restricted to the saturated patch. -/
def ch29VertexLevelKernelAction (a : {a : Fin d → Circle // torusProjection v a = 1})
    (z : U₀) : U₀ :=
  ⟨ch29DiagonalOnLevel v bounds a.1 z.1,
    ch29NonzeroPhasePatch_saturated v bounds face z.1 (ch29DiagonalOnLevel v bounds a.1 z.1) ⟨a.1,a.2,rfl⟩ z.2⟩

/-- In level product coordinates, the kernel action is trivial on the base
and multiplies each inverse phase by the inverse complementary character. -/
theorem ch29VertexLevelProduct_equivariance
    (a : {a : Fin d → Circle // torusProjection v a = 1}) (z : U₀) :
    ch29VertexLevelProductHomeomorph v bounds face b hb
      (ch29VertexLevelKernelAction v bounds face a z) =
    ((ch29VertexLevelProductHomeomorph v bounds face b hb z).1,
      fun j ↦ (a.1 j.1)⁻¹ * (ch29VertexLevelProductHomeomorph v bounds face b hb z).2 j) := by
  let y := ch29VertexLevelKernelAction v bounds face a z
  have hor : (ch29KernelOrbitSetoid v bounds).r z.1 y.1 := ⟨a.1,a.2,rfl⟩
  apply Prod.ext
  · change ch29VertexChartRetain v bounds face b hb y = ch29VertexChartRetain v bounds face b hb z
    apply Subtype.ext
    change (ch29NormalizePhase v bounds face b hb y).1 ∘ face =
      (ch29NormalizePhase v bounds face b hb z).1 ∘ face
    rw [ch29NormalizePhase_eq_of_sameOrbit v bounds face b hb z y hor]
  · funext j
    apply Subtype.ext
    let u := z.1.1 j.1
    let c := a.1 j.1
    change ((‖(c : ℂ) * u‖ : ℂ) / ((c : ℂ) * u)) =
      ((c⁻¹ * ch29ComplementInversePhase v bounds face z j : Circle) : ℂ)
    rw [norm_mul, Circle.norm_coe, one_mul, Circle.coe_mul, Circle.coe_inv]
    change ↑‖u‖ / ((c : ℂ) * u) = (c : ℂ)⁻¹ * (↑‖u‖ / u)
    field_simp [Circle.coe_ne_zero c, show u ≠ 0 from z.2 j j.2]

#print axioms ch29VertexLevelKernelAction
#print axioms ch29VertexLevelProduct_equivariance

end CannasHarness.Delzant
