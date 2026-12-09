import CannasHarness.CodexAIGCUnnumbered29LevelTrivialization

/-! # Smooth equivariant local products covering the Delzant quotient
Cannas da Silva §28.3, physical PDF 189:b008. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Delzant
open Set Topology
open scoped ContDiff Manifold
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Z" => zeroLevel v bounds
local notation "Q" => ch29KernelOrbitQuotient v bounds
local notation "T" => (Fin (d-n) → Circle)
local notation "N" => {a : Fin d → Circle // torusProjection v a = 1}
local notation "IZ" => 𝓘(ℝ,Ch29LevelModel n d)
local notation "IQ" => 𝓘(ℝ,Fin n → ℂ)
local notation "IT" => 𝓘(ℝ,ch29TorusModel (d-n))
local notation "q" => Quotient.mk (ch29KernelOrbitSetoid v bounds)

/-- Every base point has a neighborhood over which the literal Delzant
projection admits a smooth equivariant principal local product. The phase
trivialization uses inverse coordinates, so translation is by the inverse
of the complementary restriction of the genuine kernel element. -/
theorem ch29LevelProjection_smoothPrincipalLocal
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (x : Q) :
    letI := ch29LevelChartedSpace hD hF
    letI := ch29VertexChartedSpace hD hF
    letI := ch29TorusChartedSpace (d-n)
    ∃ P : Set Q, IsOpen P ∧ x ∈ P ∧
    ∃ R : OpenPartialHomeomorph Z (Q × T),
      R.source = q ⁻¹' P ∧ R.target = P ×ˢ (univ : Set T) ∧
      ContMDiffOn IZ ((IQ).prod IT) ∞ R R.source ∧
      ContMDiffOn ((IQ).prod IT) IZ ∞ R.symm R.target ∧
      (∀ z ∈ R.source, (R z).1 = q z) ∧
      ∃ χ : N ≃ₜ T, ∀ (a : N) (z : Z), z ∈ R.source →
        let y := ch29DiagonalOnLevel v bounds a.1 z
        y ∈ R.source ∧ R y = ((R z).1, (χ a)⁻¹ * (R z).2) := by
  letI := ch29LevelChartedSpace hD hF
  letI := ch29VertexChartedSpace hD hF
  letI := ch29TorusChartedSpace (d-n)
  obtain ⟨p,hp,f,b,hb,hactive,hx⟩ := ch29EveryOrbit_mem_vertexQuotientPatch v bounds hD hF x
  let c : Ch29VertexChartData v bounds := ⟨p,hp,f,b,hb,hactive⟩
  let P := ch29VertexQuotientPatch v bounds f
  let R := ch29LevelTrivialization c
  have hsrc : R.source = q ⁻¹' P :=
    (ch29LevelTrivialization_source c).trans (ch29NonzeroPhasePatch_quotientTopology v bounds f).1.symm
  refine ⟨P,ch29VertexQuotientPatch_isOpen v bounds f,hx,R,hsrc,
    ch29LevelTrivialization_target c,ch29LevelTrivialization_contMDiffOn c hD hF,
    ch29LevelTrivialization_symm_contMDiffOn c hD hF,?_,?_⟩
  · intro z hz
    have hz' := ch29LevelTrivialization_source c ▸ hz
    exact congrArg Prod.fst (ch29LevelTrivialization_apply c z hz')
  · let e := ch29LevelComplementEquiv f
    let χ := (ch29KernelComplementHomeomorph v f b hb).trans
      (Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) e)
    refine ⟨χ, fun a z hz ↦ ?_⟩
    have hz' := ch29LevelTrivialization_source c ▸ hz
    obtain ⟨hy,he⟩ := ch29LevelTrivialization_equivariant c a z hz'
    refine ⟨hy, he.trans (Prod.ext rfl ?_)⟩
    funext i
    have hc : χ a i = a.1 (e.symm i).1 := by
      have H := Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) e
        (ch29KernelComplementHomeomorph v f b hb a) (e.symm i)
      rw [Equiv.apply_symm_apply] at H
      exact H
    change (a.1 (e.symm i).1)⁻¹ * (R z).2 i = (χ a i)⁻¹ * (R z).2 i
    rw [hc]

#print axioms ch29LevelProjection_smoothPrincipalLocal
end CannasHarness.Delzant
