import CannasHarness.CodexAIGCChapter26HamiltonianIdeal

/-! §26.1 PDF172:b008: the native short exact Lie sequence of
Hamiltonian fields, symplectic fields, and global degree-one de Rham classes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26HamiltonianExact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Cyc" => deRhamCocycles E M univ 1
local notation "Hone" => DeRhamCohomology E M univ 1

local instance ch26DeRhamSequenceTrivialLieRing : LieRing Hone where
  toAddCommGroup := inferInstance
  bracket _ _ := (0 : Hone)
  add_lie _ _ _ := by change (0 : Hone) = 0 + 0; simp
  lie_add _ _ _ := by change (0 : Hone) = 0 + 0; simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (0 : Hone) = 0 + 0; simp

local instance ch26DeRhamSequenceTrivialLieAlgebra : LieAlgebra ℝ Hone where
  toModule := inferInstance
  lie_smul r _ _ := by change (0 : Hone) = r • (0 : Hone); simp

private def contractionCocyclesLinear (w : SymplecticForm E M) :
    ch26SymplecticSectionSubmodule w →ₗ[ℝ] Cyc where
  toFun X := contractionDeRhamCocycle w (ch26SectionField X.1)
    (smooth_actualSymplecticContraction w (ch26SectionField X.1)) X.2
  map_add' X Y := by
    apply Subtype.ext
    funext p
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
    let D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := W.curryLeft
    let u : E := X.1 p
    let v : E := Y.1 p
    change D (u+v) = D u + D v
    exact map_add D u v
  map_smul' r X := by
    apply Subtype.ext
    funext p
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
    let D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := W.curryLeft
    let u : E := X.1 p
    change D (r • u) = r • D u
    exact map_smul D r u

private def contractionClassLinear (w : SymplecticForm E M) :
    ch26SymplecticSectionSubmodule w →ₗ[ℝ] Hone where
  toFun X := deRhamClass (contractionCocyclesLinear w X)
  map_add' X Y := by
    rw [map_add]
    rfl
  map_smul' r X := by
    rw [map_smul]
    rfl

private theorem contractionClassLinear_apply (w : SymplecticForm E M)
    (X : ch26SymplecticSectionSubmodule w) :
    contractionClassLinear w X = symplecticClass w (ch26SymplecticSectionEquiv w X) := rfl

private theorem contractionClassLinear_eq_zero_iff (w : SymplecticForm E M)
    (X : ch26SymplecticSectionSubmodule w) :
    contractionClassLinear w X = 0 ↔ X ∈ ch26HamiltonianSectionIdeal w := by
  rw [contractionClassLinear_apply, symplecticClass_eq_zero_iff, ch26HamiltonianSectionIdeal_mem_iff]
  change (∃ Y : HamiltonianFields w, Y.1 = ch26SectionField X.1) ↔ _
  exact ⟨fun ⟨Y,h⟩ => h ▸ Y.2, fun ⟨H,h⟩ => ⟨⟨ch26SectionField X.1,H,h⟩,rfl⟩⟩

/-- The actual contraction-class Lie homomorphism into the abelian
degree-one de Rham cohomology. -/
def ch26SymplecticToDeRham (w : SymplecticForm E M) :
    ch26SymplecticSectionSubmodule w →ₗ⁅ℝ⁆ Hone where
  toLinearMap := contractionClassLinear w
  map_lie' := by
    intro X Y
    change contractionClassLinear w ⁅X,Y⁆ = 0
    exact (contractionClassLinear_eq_zero_iff w _).2
      (ch26_bracket_mem_HamiltonianSectionIdeal w X Y)

theorem ch26SymplecticToDeRham_apply (w : SymplecticForm E M)
    (X : ch26SymplecticSectionSubmodule w) :
    ch26SymplecticToDeRham w X = symplecticClass w (ch26SymplecticSectionEquiv w X) := rfl

/-- The established surjectivity is for the actual global de Rham quotient. -/
theorem ch26SymplecticToDeRham_surjective (w : SymplecticForm E M) :
    Function.Surjective (ch26SymplecticToDeRham w) := by
  intro c
  obtain ⟨X,hX⟩ := symplecticClass_surjective w c
  refine ⟨(ch26SymplecticSectionEquiv w).symm X, ?_⟩
  rw [ch26SymplecticToDeRham_apply, Equiv.apply_symm_apply]
  exact hX

theorem ch26SymplecticToDeRham_ker (w : SymplecticForm E M) :
    LinearMap.ker (ch26SymplecticToDeRham w).toLinearMap =
      (ch26HamiltonianSectionIdeal w).toSubmodule := by
  ext X
  rw [LinearMap.mem_ker]
  exact contractionClassLinear_eq_zero_iff w X

/-- The first short exact sequence, with the two actual Lie maps,
requires no connectedness, compactness, or orientation. -/
theorem ch26HamiltonianSymplecticDeRham_shortExact (w : SymplecticForm E M) :
    Function.Injective (ch26HamiltonianSectionIdeal w).incl ∧
      LinearMap.range (ch26HamiltonianSectionIdeal w).incl.toLinearMap =
        LinearMap.ker (ch26SymplecticToDeRham w).toLinearMap ∧
      Function.Surjective (ch26SymplecticToDeRham w) := by
  refine ⟨Subtype.val_injective, ?_, ch26SymplecticToDeRham_surjective w⟩
  rw [ch26SymplecticToDeRham_ker]
  ext X
  rw [LinearMap.mem_range]
  change (∃ Y : ch26HamiltonianSectionIdeal w, Y.1 = X) ↔
    X ∈ ch26HamiltonianSectionIdeal w
  exact ⟨fun ⟨Y,h⟩ => h ▸ Y.2, fun h => ⟨⟨X,h⟩,rfl⟩⟩

#print axioms ch26SymplecticToDeRham
#print axioms ch26SymplecticToDeRham_apply
#print axioms ch26SymplecticToDeRham_surjective
#print axioms ch26SymplecticToDeRham_ker
#print axioms ch26HamiltonianSymplecticDeRham_shortExact
end CannasHarness.Smooth.Ch26HamiltonianExact
