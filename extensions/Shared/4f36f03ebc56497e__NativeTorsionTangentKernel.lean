import CannasHarness.NativeFiniteSmoothAction
import Mathlib.Data.ZMod.QuotientGroup

open Bundle
open scoped Manifold
noncomputable section

namespace CannasHarness.NativeDelzant

variable {E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold (𝓘(ℝ, E)) 1 M] [PreconnectedSpace M]
  [Group G] [MulAction G M] [FaithfulSMul G M]

/-- A finite-order element of an effective smooth action cannot act
trivially on the actual tangent space at a fixed point unless it is
the identity. This does not require the whole acting group to be finite. -/
theorem eq_one_of_finiteOrder_trivial_tangent_action
    (hs : ∀ g : G, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (fun y : M => g • y))
    (g : G) (hg : IsOfFinOrder g) {x : M}
    (ht : ∀ v : TangentSpace (𝓘(ℝ, E)) x,
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => g • y)
        (⟨x, v⟩ : TangentBundle (𝓘(ℝ, E)) M) = ⟨x, v⟩) :
    g = 1 := by
  classical
  let I := 𝓘(ℝ, E)
  have hpow : ∀ (n : ℕ) (v : TangentSpace I x),
      tangentMap I I (fun y : M => (g ^ n) • y)
        (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩ := by
    intro n
    induction n with
    | zero =>
      intro v
      have h : (fun y : M => (g ^ (0 : ℕ)) • y) = id := by
        funext y
        rw [pow_zero, one_smul, id_eq]
      rw [h, tangentMap_id]
      rfl
    | succ n ih =>
      intro v
      have h : (fun y : M => (g ^ (n + 1)) • y) =
          (fun y : M => g • y) ∘ (fun y : M => (g ^ n) • y) := by
        funext y
        simp only [pow_succ', mul_smul, Function.comp_apply]
      rw [h, tangentMap_comp ((hs g).mdifferentiable one_ne_zero)
        ((hs (g ^ n)).mdifferentiable one_ne_zero), Function.comp_apply, ih v, ht v]
  letI : Fintype (Subgroup.zpowers g) := hg.finite_zpowers.fintype
  have hzero : ∀ (h : Subgroup.zpowers g) (v : TangentSpace I x),
      tangentMap I I (fun y : M => h • y) (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩ := by
    intro h v
    change tangentMap I I (fun y : M => (h : G) • y) ⟨x, v⟩ = ⟨x, v⟩
    obtain ⟨n, hn⟩ := hg.mem_powers_iff_mem_zpowers.mpr h.property
    rw [← hn]
    exact hpow n v
  have hact := finiteSmoothAction_eq_id
    (fun h : Subgroup.zpowers g => hs (h : G)) hzero
  exact eq_of_smul_eq_smul (fun y : M => (hact ⟨g, Subgroup.mem_zpowers g⟩ y).trans (one_smul G y).symm)

end CannasHarness.NativeDelzant
