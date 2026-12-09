import CannasHarness.CannasSix.Ch18.StandardRealPeriodQuotient
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Actual lattice classification for Lemma 18.11. A genuine discrete
additive subgroup of Euclidean space is the integer lattice in
its real span. The complementary factor is the orthogonal complement,
with its real dimension; the continuous linear change identifies
exactly the original subgroup with the standard period kernel. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section
open Set Function Submodule
open scoped RealInnerProductSpace
namespace CannasHarness.Smooth.Ch18StandardPeriods

/-- There is a continuous real linear normalization of every actual
discrete subgroup to the exact standard period subgroup. The rank is
the dimension of its real span, including rank zero and full rank. -/
theorem discretePeriodSubgroup_normalize (n : ℕ) (H : AddSubgroup (EC n)) [DiscreteTopology H] :
    ∃ k ≤ n, ∃ L : EC n ≃L[ℝ] TimeProduct (n - k) k,
      ∀ x : EC n, x ∈ H ↔ L x ∈ (standardPeriodMap (n - k) k).ker := by
  classical
  let W : Submodule ℝ (EC n) := Submodule.span ℝ (H : Set (EC n))
  let K : Submodule ℤ W := H.toIntSubmodule.comap (W.subtype.restrictScalars ℤ)
  have hIm : W.subtype '' (K : Set W) = (H : Set (EC n)) := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hx
      have hw : x ∈ W := Submodule.subset_span hx
      exact ⟨⟨x,hw⟩,hx,rfl⟩
  letI : DiscreteTopology K := DiscreteTopology.preimage_of_continuous_injective
    (H : Set (EC n)) W.subtype.continuous_of_finiteDimensional W.injective_subtype
  letI : IsZLattice ℝ K := ⟨by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,hIm]⟩
  letI : Module.Finite ℤ K := ZLattice.module_finite ℝ K
  letI : Module.Free ℤ K := ZLattice.module_free ℝ K
  let k : ℕ := Module.finrank ℝ W
  have hk : k ≤ n := W.finrank_le.trans_eq finrank_euclideanSpace_fin
  let b₀ := Module.Free.chooseBasis ℤ K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ K) = Fintype.card (Fin k) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ K, Fintype.card_fin]
  let b : Module.Basis (Fin k) ℤ K := b₀.reindex (Fintype.equivOfCardEq hcard)
  let a : Module.Basis (Fin k) ℝ W := b.ofZLatticeBasis ℝ K
  let T : W ≃L[ℝ] EC k :=
    (a.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm).toContinuousLinearEquiv
  have hT (w : W) (i : Fin k) : T w i = a.repr w i := rfl
  have hcoords (w : W) : w ∈ K ↔ ∀ i : Fin k, ∃ z : ℤ, T w i = (z : ℝ) := by
    constructor
    · intro hw i
      let y : K := ⟨w,hw⟩
      exact ⟨b.repr y i,(hT w i).trans (b.ofZLatticeBasis_repr_apply ℝ K y i)⟩
    · intro h
      choose z hz using h
      let y : K := b.equivFun.symm z
      have he : T (y.val) = T w := by
        ext i
        have hy : b.repr y i = z i :=
          congrArg (fun a : Fin k → ℤ => a i) (b.equivFun.apply_symm_apply z)
        calc
          T (y.val) i = a.repr y.val i := hT _ _
          _ = (b.repr y i : ℝ) := b.ofZLatticeBasis_repr_apply ℝ K y i
          _ = (z i : ℝ) := congrArg (fun Z : ℤ => (Z : ℝ)) hy
          _ = T w i := (hz i).symm
      rw [← T.injective he]
      exact y.property
  let P : EC n ≃L[ℝ] Wᗮ × W :=
    ((Wᗮ).prodEquivOfIsCompl W W.isCompl_orthogonal.symm).symm.toContinuousLinearEquiv
  have hP (u : Wᗮ) (w : W) : P.symm (u,w) = u.val + w.val := rfl
  have hc : Module.finrank ℝ Wᗮ = Module.finrank ℝ (EC (n - k)) := by
    rw [finrank_euclideanSpace_fin]
    exact Submodule.finrank_add_finrank_orthogonal' (K := W)
      (by rw [finrank_euclideanSpace_fin]; exact Nat.add_sub_of_le hk)
  let F : Wᗮ ≃L[ℝ] EC (n - k) := ContinuousLinearEquiv.ofFinrankEq hc
  let L : EC n ≃L[ℝ] TimeProduct (n - k) k := P.trans (F.prodCongr T)
  have hL (x : EC n) : L x = (F (P x).1,T (P x).2) := rfl
  have hsplit (x : EC n) : x ∈ H ↔ (P x).1 = 0 ∧ (P x).2 ∈ K := by
    constructor
    · intro hx
      let w : W := ⟨x,Submodule.subset_span hx⟩
      have he : P x = (0,w) := by
        apply P.symm.injective
        rw [P.symm_apply_apply,hP]
        change x = 0 + x
        exact (zero_add x).symm
      have hw : w ∈ K := hx
      exact ⟨congrArg Prod.fst he, (congrArg Prod.snd he).symm ▸ hw⟩
    · rintro ⟨h₁,h₂⟩
      have he : P x = (0,(P x).2) := Prod.ext h₁ rfl
      have hx : x = ((P x).2 : EC n) := by
        have hh := congrArg P.symm he
        rw [P.symm_apply_apply,hP] at hh
        exact hh.trans (zero_add _)
      rw [hx]
      exact h₂
  refine ⟨k,hk,L,?_⟩
  intro x
  rw [mem_standardPeriods_iff,hL,hsplit]
  have hzero : (P x).1 = 0 ↔ F (P x).1 = 0 :=
    ⟨fun h => h.symm ▸ F.map_zero,fun h => F.injective (h.trans F.map_zero.symm)⟩
  exact and_congr hzero (hcoords (P x).2)

end CannasHarness.Smooth.Ch18StandardPeriods
