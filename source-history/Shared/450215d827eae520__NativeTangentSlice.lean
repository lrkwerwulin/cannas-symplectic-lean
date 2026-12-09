import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
open LinearMap (BilinForm)
open Module
open scoped InnerProductSpace
namespace CannasHarness.NativeTangentSlice

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup J] [Module ℝ J]

def tangentSlice (ω : BilinForm ℝ V) (L : Submodule ℝ V) : Submodule ℝ V :=
  ω.orthogonal L ⊓ Lᗮ

/-- The actual infinitesimal Hamiltonian identity identifies the kernel
of the momentum differential with the symplectic orthogonal. -/
theorem differential_kernel (ω : BilinForm ℝ V) (ξ : J →ₗ[ℝ] V)
    (d : V →ₗ[ℝ] Module.Dual ℝ J) (h : ∀ v a, d v a = ω (ξ a) v) :
    d.ker = ω.orthogonal ξ.range := by
  ext v
  change d v = 0 ↔ ∀ u ∈ ξ.range, ω u v = 0
  constructor
  · rintro hv _ ⟨a,rfl⟩
    rw [← h, hv]
    rfl
  · intro hv
    ext a
    exact (h v a).trans (hv _ ⟨a,rfl⟩)

/-- Infinitesimal invariance of momentum makes the orbit isotropic. -/
theorem orbit_isotropic (ω : BilinForm ℝ V) (ξ : J →ₗ[ℝ] V)
    (d : V →ₗ[ℝ] Module.Dual ℝ J) (h : ∀ v a, d v a = ω (ξ a) v)
    (hinv : ∀ a b, d (ξ a) b = 0) : ξ.range ≤ ω.orthogonal ξ.range := by
  rw [← differential_kernel ω ξ d h]
  rintro v ⟨a,rfl⟩
  change d (ξ a) = 0
  ext b
  exact hinv a b

/-- A stabilizer operator preserving the Euclidean form, symplectic
form and orbit subspace preserves the selected slice. -/
theorem slice_mapsTo (ω : BilinForm ℝ V) (L : Submodule ℝ V) (e : V ≃ₗᵢ[ℝ] V)
    (hω : ∀ u v, ω (e u) (e v) = ω u v)
    (hL : ∀ v, e v ∈ L ↔ v ∈ L) {v : V} (hv : v ∈ tangentSlice ω L) :
    e v ∈ tangentSlice ω L := by
  refine ⟨?_, (L.mem_orthogonal _).2 ?_⟩
  · intro u hu
    have hu' : e.symm u ∈ L := (hL _).1 (by simpa using hu)
    change ω u (e v) = 0
    rw [← e.apply_symm_apply u,hω]
    exact hv.1 _ hu'
  · intro u hu
    have hu' : e.symm u ∈ L := (hL _).1 (by simpa using hu)
    rw [← e.apply_symm_apply u,e.inner_map_map]
    exact (L.mem_orthogonal _).1 hv.2 _ hu'

variable [FiniteDimensional ℝ V]

theorem orbit_sup_slice (ω : BilinForm ℝ V) (L : Submodule ℝ V)
    (hL : L ≤ ω.orthogonal L) : L ⊔ tangentSlice ω L = ω.orthogonal L := by
  rw [tangentSlice, inf_comm, ← sup_inf_assoc_of_le _ hL,
    L.isCompl_orthogonal.sup_eq_top, top_inf_eq]

theorem orbit_disjoint_slice (ω : BilinForm ℝ V) (L : Submodule ℝ V) :
    Disjoint L (tangentSlice ω L) :=
  L.isCompl_orthogonal.disjoint.mono_right inf_le_right

theorem slice_nondegenerate (ω : BilinForm ℝ V) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (L : Submodule ℝ V) (hL : L ≤ ω.orthogonal L) :
    (ω.restrict (tangentSlice ω L)).Nondegenerate := by
  apply ω.nondegenerate_restrict_of_disjoint_orthogonal ha.isRefl
  rw [Submodule.disjoint_def]
  intro v hv horth
  have hbig : v ∈ ω.orthogonal (ω.orthogonal L) := by
    intro y hy
    rw [← orbit_sup_slice ω L hL] at hy
    obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hy
    change ω (a+b) v = 0
    rw [map_add, LinearMap.add_apply]
    rw [hv.1 a ha', horth b hb', add_zero]
  rw [ω.orthogonal_orthogonal hn ha.isRefl] at hbig
  exact Submodule.disjoint_def.mp (orbit_disjoint_slice ω L) v hbig hv

theorem tangent_slice_of_momentum (ω : BilinForm ℝ V) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (ξ : J →ₗ[ℝ] V) (d : V →ₗ[ℝ] Module.Dual ℝ J)
    (h : ∀ v a, d v a = ω (ξ a) v) (hinv : ∀ a b, d (ξ a) b = 0) :
    ξ.range ⊔ tangentSlice ω ξ.range = d.ker ∧
      Disjoint ξ.range (tangentSlice ω ξ.range) ∧
      (ω.restrict (tangentSlice ω ξ.range)).Nondegenerate := by
  have hL := orbit_isotropic ω ξ d h hinv
  rw [differential_kernel ω ξ d h]
  exact ⟨orbit_sup_slice ω ξ.range hL, orbit_disjoint_slice ω ξ.range,
    slice_nondegenerate ω ha hn ξ.range hL⟩

end CannasHarness.NativeTangentSlice
