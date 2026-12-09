import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace
open Module.End Submodule

namespace CannasHarness.NativeDelzant

/-- No finiteness hypothesis on the indexing family. Inducts on ambient
dimension by restricting to the genuine eigenspaces of one nonscalar
symmetric operator. -/
theorem commutingSymmetric_jointSpan {𝕜 V I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : I → V →ₗ[𝕜] V) (hs : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    (⨆ χ : I → 𝕜, ⨅ i, Module.End.eigenspace (T i) (χ i)) = ⊤ := by
  classical
  generalize hn : Module.finrank 𝕜 V = n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases h : ∀ i, ∃ a : 𝕜, Module.End.eigenspace (T i) a = ⊤
    · choose χ hχ using h
      apply top_unique
      have htop : (⨅ i, Module.End.eigenspace (T i) (χ i)) = ⊤ := by
        simp only [hχ, iInf_top]
      rw [← htop]
      exact le_iSup (fun ψ : I → 𝕜 => ⨅ i, Module.End.eigenspace (T i) (ψ i)) χ
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have htop : (⨆ a : 𝕜, Module.End.eigenspace (T j) a) = ⊤ :=
        Submodule.orthogonal_eq_bot_iff.mp
          (hs j).orthogonalComplement_iSup_eigenspaces_eq_bot
      apply top_unique
      rw [← htop]
      apply iSup_le
      intro a
      let P := Module.End.eigenspace (T j) a
      have hdim : Module.finrank 𝕜 P < n := by
        rw [← hn]
        exact Submodule.finrank_lt (fun he => hj ⟨a,he⟩)
      have hinv (i : I) (v : V) (hv : v ∈ P) : T i v ∈ P := by
        apply Module.End.mem_eigenspace_iff.mpr
        have he := DFunLike.congr_fun (hc j i).eq v
        change T j (T i v) = T i (T j v) at he
        rw [he, Module.End.mem_eigenspace_iff.mp hv, map_smul]
      let R : I → P →ₗ[𝕜] P := fun i => (T i).restrict (hinv i)
      have hRs (i : I) : (R i).IsSymmetric := (hs i).restrict_invariant (hinv i)
      have hRc (i j : I) : Commute (R i) (R j) := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact DFunLike.congr_fun (hc i j).eq v.val
      have hP : (⨆ χ : I → 𝕜, ⨅ i, Module.End.eigenspace (R i) (χ i)) = ⊤ :=
        ih (Module.finrank 𝕜 P) hdim R hRs hRc rfl
      have hpMap :
          (⨆ χ : I → 𝕜, ⨅ i, Module.End.eigenspace (R i) (χ i)).map P.subtype ≤
            ⨆ χ : I → 𝕜, ⨅ i, Module.End.eigenspace (T i) (χ i) := by
        rw [Submodule.map_iSup]
        apply iSup_le
        intro χ
        refine le_trans ?_ (le_iSup (fun ψ : I → 𝕜 => ⨅ i,
          Module.End.eigenspace (T i) (ψ i)) χ)
        rintro v ⟨u, hu, rfl⟩
        change u ∈ (⨅ i, Module.End.eigenspace (R i) (χ i)) at hu
        rw [Submodule.mem_iInf] at hu ⊢
        intro i
        apply Module.End.mem_eigenspace_iff.mpr
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hu i))
      rwa [hP, Submodule.map_top, Submodule.range_subtype] at hpMap

/-- Distinct simultaneous eigenvalue families yield orthogonal subspaces. -/
theorem commutingSymmetric_jointOrthogonal {𝕜 V I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : I → V →ₗ[𝕜] V) (hs : ∀ i, (T i).IsSymmetric) :
    Pairwise (fun χ ψ : I → 𝕜 =>
      (⨅ i, Module.End.eigenspace (T i) (χ i)) ⟂
      (⨅ i, Module.End.eigenspace (T i) (ψ i))) := by
  classical
  intro χ ψ hχψ
  obtain ⟨i,hi⟩ : ∃ i, χ i ≠ ψ i := by
    by_contra hn
    push Not at hn
    exact hχψ (funext hn)
  have he : Module.End.eigenspace (T i) (χ i) ⟂ Module.End.eigenspace (T i) (ψ i) := by
    intro u hu v hv
    exact (hs i).orthogonalFamily_eigenspaces hi.symm ⟨v,hv⟩ ⟨u,hu⟩
  exact he.mono
    (iInf_le (fun j => Module.End.eigenspace (T j) (χ j)) i)
    (iInf_le (fun j => Module.End.eigenspace (T j) (ψ j)) i)

end CannasHarness.NativeDelzant
