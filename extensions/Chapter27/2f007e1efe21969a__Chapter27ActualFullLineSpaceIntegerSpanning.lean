import CannasHarness.Chapter27ActualClosedLiftFloorPigeonhole
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

noncomputable section
open Set Function Metric Topology
open scoped BigOperators

namespace CannasHarness.Smooth.Ch27ActualClosureTorus
open Ch27ClosedLiftLattice
variable {I : Type*} [Fintype I]

/-- The whole actual full-real-line space of the closed lifted subgroup
is spanned by its REAL coordinate vectors coming from ACTUAL integer
directions. Floor n·w has finitely many quotient values; one infinite
fiber gives normalized integer differences converging to w. No lattice
basis or closed subgroup theorem is taken as input. -/
theorem actual_closed_lift_full_line_space_spanned_by_integer_vectors
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ k : I → ℤ, realIntegerLatticePoint k∈A) :
    Submodule.span ℝ (realIntegerLatticePoint '' {k : I → ℤ |
      realIntegerLatticePoint k∈fullRealLineSpace A}) = fullRealLineSpace A := by
  classical
  let W := fullRealLineSpace A
  let S := realIntegerLatticePoint '' {k : I → ℤ | realIntegerLatticePoint k∈W}
  let L := Submodule.span ℝ S
  change L=W
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨k,hk,rfl⟩; exact hk)
  · intro w hw
    letI : IsClosed (W : Set (I → ℝ)) := actual_full_line_space_closed A hA
    let B := quotientFullLineImage A
    obtain ⟨hB,hdB₀⟩ := actual_full_line_quotient_closed_discrete A hA
    have hdB : IsDiscrete (B : Set ((I → ℝ) ⧸ W)) :=
      SetLike.isDiscrete_iff_discreteTopology.mpr hdB₀
    let P : (I → ℝ) →L[ℝ] ((I → ℝ) ⧸ W) := W.mkQL
    have hwP : P w=0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    let k (n : ℕ) (i : I) : ℤ := ⌊(n : ℝ)*w i⌋
    let e (n : ℕ) := realIntegerLatticePoint (k n)-(n : ℝ) • w
    let K : Set (I → ℝ) := pi univ (fun _ => Icc (-1 : ℝ) 0)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have heK (n : ℕ) : e n∈K := by
      intro i _hi
      change (-1 : ℝ)≤(k n i : ℝ)-(n : ℝ)*w i ∧ (k n i : ℝ)-(n : ℝ)*w i≤0
      have hh : (n : ℝ)*w i<(k n i : ℝ)+1 := Int.lt_floor_add_one _
      exact ⟨by linarith only [hh],sub_nonpos.mpr (Int.floor_le _)⟩
    have heNorm (n : ℕ) : ‖e n‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      obtain ⟨hlo,hhi⟩ := heK n i (mem_univ i)
      change ‖(e n) i‖≤(1 : ℝ)
      rw [Real.norm_eq_abs,abs_of_nonpos hhi]
      linarith only [hlo]
    let C := P '' K ∩ (B : Set ((I → ℝ) ⧸ W))
    have hC : C.Finite :=
      ((hK.image P.continuous).inter_right hB).finite (hdB.mono inter_subset_right)
    letI : Finite C := hC
    have hCmem (n : ℕ) : P (realIntegerLatticePoint (k n))∈C := by
      refine ⟨⟨e n,heK n,?_⟩,?_⟩
      · change P (realIntegerLatticePoint (k n)-(n : ℝ) • w)=_
        rw [map_sub,map_smul,hwP,smul_zero,sub_zero]
      · exact ⟨realIntegerLatticePoint (k n),hZ _,rfl⟩
    let f (n : ℕ) : C := ⟨_,hCmem n⟩
    obtain ⟨q,hInf⟩ := Finite.exists_infinite_fiber f
    obtain ⟨n₀,hn₀⟩ := hInf.nonempty
    have hLClosed : IsClosed (L : Set (I → ℝ)) := L.closed_of_finiteDimensional
    change w∈(L : Set (I → ℝ))
    rw [← hLClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt ((n₀ : ℝ)+2/ε)
    have hInfSet : (f ⁻¹' {q}).Infinite := infinite_coe_iff.mp hInf
    obtain ⟨n,hn,hnN⟩ := hInfSet.exists_gt N
    have hN' : (N : ℝ)<(n : ℝ) := by exact_mod_cast hnN
    let δ := (n : ℝ)-(n₀ : ℝ)
    have hLarge : 2/ε<δ := by dsimp only [δ]; linarith only [hN,hN']
    have hd : 0<δ := (div_pos (by norm_num) hε).trans hLarge
    have hQ : f n=f n₀ := (mem_singleton_iff.mp hn).trans (mem_singleton_iff.mp hn₀).symm
    have hP : P (realIntegerLatticePoint (k n))=P (realIntegerLatticePoint (k n₀)) :=
      congrArg Subtype.val hQ
    have hW : realIntegerLatticePoint (k n-k n₀)∈W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change P (realIntegerLatticePoint (k n-k n₀))=0
      rw [realIntegerLatticePoint_sub,map_sub,hP,sub_self]
    let u := δ⁻¹ • realIntegerLatticePoint (k n-k n₀)
    have hu : u∈L := L.smul_mem _ (Submodule.subset_span (show realIntegerLatticePoint (k n-k n₀)∈S from
      ⟨k n-k n₀,hW,rfl⟩))
    refine ⟨u,hu,?_⟩
    have hInt : realIntegerLatticePoint (k n-k n₀) = δ • w + (e n-e n₀) := by
      rw [realIntegerLatticePoint_sub]
      dsimp only [δ,e]
      rw [sub_smul]
      abel
    have hErr : u-w=δ⁻¹ • (e n-e n₀) := by
      dsimp only [u]
      rw [hInt,smul_add,smul_smul,inv_mul_cancel₀ hd.ne',one_smul,add_sub_cancel_left]
    rw [dist_eq_norm,norm_sub_rev,hErr,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    calc
      δ⁻¹* ‖e n-e n₀‖ ≤ δ⁻¹*(‖e n‖+‖e n₀‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hd.le)
      _ ≤ δ⁻¹*2 := by gcongr; linarith [heNorm n,heNorm n₀]
      _ < ε := by
        rw [mul_comm,← div_eq_mul_inv]
        exact (div_lt_iff₀ hd).mpr (by
          have hh := (div_lt_iff₀ hε).mp hLarge
          simpa only [mul_comm] using hh)

/-- A finite independent integer spanning array is actually selected
for the true full-line space; no topology on a presumed lattice basis
or primitive/saturated parametrization is postulated. -/
theorem actual_closed_lift_has_integer_basis_family
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ k : I → ℤ, realIntegerLatticePoint k∈A) :
    ∃ (n : ℕ) (k : Fin n → I → ℤ), n=Module.finrank ℝ (fullRealLineSpace A) ∧
      (∀ j, realIntegerLatticePoint (k j)∈fullRealLineSpace A) ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j)))=fullRealLineSpace A := by
  let S := realIntegerLatticePoint '' {k : I → ℤ | realIntegerLatticePoint k∈fullRealLineSpace A}
  have hS : Submodule.span ℝ S=fullRealLineSpace A :=
    actual_closed_lift_full_line_space_spanned_by_integer_vectors A hA hZ
  obtain ⟨f,hf,hSpan,hLi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose k hkW hkVal using hf
  have he : (fun j => realIntegerLatticePoint (k j))=f := funext hkVal
  refine ⟨_,k,congrArg (fun W : Submodule ℝ (I → ℝ) => Module.finrank ℝ W) hS,hkW,?_⟩
  rw [he]
  exact ⟨hLi,hSpan.trans hS⟩

#print axioms actual_closed_lift_full_line_space_spanned_by_integer_vectors
#print axioms actual_closed_lift_has_integer_basis_family
end CannasHarness.Smooth.Ch27ActualClosureTorus
