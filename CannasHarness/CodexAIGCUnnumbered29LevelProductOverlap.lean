import CannasHarness.CodexAIGCUnnumbered29LevelProductSmooth
import CannasHarness.CodexAIGCUnnumbered29VertexCover

/-! # Smooth transitions of the actual Delzant level product coordinates
Cannas da Silva, physical PDF 189:b006 and b008. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option warningAsError true
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
open scoped ContDiff
variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (f g : Fin n ↪ Fin d)
variable (b c : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (f i) = b i) (hc : ∀ i, v (g i) = c i)
local notation "Jf" => {j : Fin d // j ∉ Set.range f}
local notation "Jg" => {j : Fin d // j ∉ Set.range g}
local notation "Xf" => ((Fin n → ℂ) × (Jf → ℂ))
local notation "Xg" => ((Fin n → ℂ) × (Jg → ℂ))
local notation "Wf" => ch29SliceCoordinateDomain v bounds f b hb
local notation "Uf" => ch29NonzeroPhasePatch v bounds f
local notation "Ug" => ch29NonzeroPhasePatch v bounds g

/-- Open ambient domain on which the level product transition is smooth. -/
def ch29LevelTransitionAmbientDomain : Set Xf :=
  ch29VertexLevelProductAmbientDomain v bounds f b hb ∩
    ch29VertexLevelProductAmbientFill v bounds f b hb ⁻¹' ch29OmittedNonzero g

theorem ch29LevelTransitionAmbientDomain_isOpen :
    IsOpen (ch29LevelTransitionAmbientDomain v bounds f g b hb) := by
  exact ContinuousOn.isOpen_inter_preimage
    (ch29VertexLevelProductAmbientFill_smooth v bounds f b hb).continuousOn
    (ch29VertexLevelProductAmbientDomain_isOpen v bounds f b hb) (ch29OmittedNonzero_isOpen g)

/-- Explicit ambient extension of the actual level transition. -/
def ch29LevelTransitionAmbientFormula : Xf → Xg :=
  ch29VertexLevelProductAmbientCoords v g c ∘ ch29VertexLevelProductAmbientFill v bounds f b hb

theorem ch29LevelTransitionAmbientFormula_smooth :
    ContDiffOn ℝ ∞ (ch29LevelTransitionAmbientFormula v bounds f g b c hb)
      (ch29LevelTransitionAmbientDomain v bounds f g b hb) :=
  (ch29VertexLevelProductAmbientCoords_smooth v g c).comp
    ((ch29VertexLevelProductAmbientFill_smooth v bounds f b hb).mono fun _ h ↦ h.1)
    (fun _ h ↦ h.2)

theorem ch29LevelTransitionAmbientDomain_iff (x : Wf × (Jf → Circle)) :
    (x.1.1, fun j ↦ (x.2 j : ℂ)) ∈ ch29LevelTransitionAmbientDomain v bounds f g b hb ↔
      ((ch29VertexLevelProductHomeomorph v bounds f b hb).symm x).1 ∈ Ug := by
  let a : Xf := (x.1.1, fun j ↦ (x.2 j : ℂ))
  have ha : a ∈ ch29VertexLevelProductAmbientDomain v bounds f b hb :=
    ⟨x.1.2, fun j ↦ Circle.coe_ne_zero (x.2 j)⟩
  change a ∈ ch29VertexLevelProductAmbientDomain v bounds f b hb ∩
    ch29VertexLevelProductAmbientFill v bounds f b hb ⁻¹' ch29OmittedNonzero g ↔ _
  rw [mem_inter_iff, and_iff_right ha, mem_preimage, ch29VertexLevelProductAmbientFill_eq v bounds f b hb x]
  rfl

/-- On the real overlap the extension equals exactly the chart transition on
the same point of the literal zero level. -/
theorem ch29LevelTransitionAmbientFormula_eq (x : Wf × (Jf → Circle))
    (hx : ((ch29VertexLevelProductHomeomorph v bounds f b hb).symm x).1 ∈ Ug) :
    let z : Ug := ⟨((ch29VertexLevelProductHomeomorph v bounds f b hb).symm x).1, hx⟩
    ch29LevelTransitionAmbientFormula v bounds f g b c hb (x.1.1, fun j ↦ (x.2 j : ℂ)) =
      ((ch29VertexLevelProductHomeomorph v bounds g c hc z).1.1,
        fun j ↦ ((ch29VertexLevelProductHomeomorph v bounds g c hc z).2 j : ℂ)) := by
  dsimp only [ch29LevelTransitionAmbientFormula, Function.comp_def]
  rw [ch29VertexLevelProductAmbientFill_eq v bounds f b hb x]
  exact ch29VertexLevelProductAmbientCoords_eq v bounds g c hc
    ⟨((ch29VertexLevelProductHomeomorph v bounds f b hb).symm x).1, hx⟩

/-- The level itself is covered by the already accepted saturated vertex
patches. Uses the actual orbit cover, not a replacement level space. -/
theorem ch29EveryLevelPoint_mem_vertexPatch
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : zeroLevel v bounds) :
    ∃ p ∈ (halfspacePolytope v bounds).extremePoints ℝ,
      ∃ (face : Fin n ↪ Fin d) (basis : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
        (∀ i, v (face i) = basis i) ∧
        (∀ i, dualProjection v p i = bounds i ↔ i ∈ range face) ∧
        z ∈ ch29NonzeroPhasePatch v bounds face := by
  let q := Quotient.mk (ch29KernelOrbitSetoid v bounds)
  obtain ⟨p,hp,face,basis,hbasis,hI,hq⟩ := ch29EveryOrbit_mem_vertexQuotientPatch v bounds hD hF (q z)
  refine ⟨p,hp,face,basis,hbasis,hI,?_⟩
  exact (ch29NonzeroPhasePatch_quotientTopology v bounds face).1 ▸ hq

#print axioms ch29LevelTransitionAmbientDomain_isOpen
#print axioms ch29LevelTransitionAmbientFormula_smooth
#print axioms ch29LevelTransitionAmbientDomain_iff
#print axioms ch29LevelTransitionAmbientFormula_eq
#print axioms ch29EveryLevelPoint_mem_vertexPatch
end CannasHarness.Delzant
