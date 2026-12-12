import CannasHarness.Chapter27ClosedSubgroupQuotientDiscrete
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

noncomputable section
open Set Function Topology

namespace CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {I : Type*}

/-- Literal coordinate inclusion of the full integer lattice. -/
def realIntegerLatticePoint (z : I → ℤ) : I → ℝ := fun i => z i

theorem realIntegerLatticePoint_sub (z w : I → ℤ) :
    realIntegerLatticePoint (z-w) = realIntegerLatticePoint z-realIntegerLatticePoint w := by
  funext i
  exact Int.cast_sub _ _

variable [Fintype I]

/-- Elementary exact lattice direction theorem. Real line + actual
full integer lattice in the closed subgroup implies a nonzero entire
INTEGER-direction line in that same subgroup. After normalizing a
nonzero coordinate, the integer floors at natural multiples are
distinct, while their quotient values lie in one compact subset of
the genuine discrete quotient subgroup. Nothing about a closed
subgroup Lie atlas or an integer basis of the line space is assumed. -/
theorem actual_closed_lift_real_line_has_integer_line
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ z : I → ℤ, realIntegerLatticePoint z∈A)
    (hLine : ∃ v : I → ℝ, v≠0 ∧ v∈fullRealLineSpace A) :
    ∃ z : I → ℤ, z≠0 ∧ realIntegerLatticePoint z∈fullRealLineSpace A := by
  classical
  obtain ⟨v,hv0,hv⟩ := hLine
  have hpivot : ∃ j, v j≠0 := by
    by_contra! h
    exact hv0 (funext h)
  obtain ⟨j,hj⟩ := hpivot
  let W := fullRealLineSpace A
  letI : IsClosed (W : Set (I → ℝ)) := actual_full_line_space_closed A hA
  let B := quotientFullLineImage A
  have hB : IsClosed (B : Set ((I → ℝ) ⧸ W)) :=
    (actual_full_line_quotient_closed_discrete A hA).1
  have hdB : IsDiscrete (B : Set ((I → ℝ) ⧸ W)) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr (actual_full_line_quotient_closed_discrete A hA).2
  let P : (I → ℝ) →L[ℝ] ((I → ℝ) ⧸ W) := W.mkQL
  let u : I → ℝ := (v j)⁻¹ • v
  have hu : u∈W := W.smul_mem _ hv
  have huj : u j=1 := inv_mul_cancel₀ hj
  have hPu : P u=0 := (Submodule.Quotient.mk_eq_zero W).mpr hu
  let k (n : ℕ) (i : I) : ℤ := ⌊(n : ℝ)*u i⌋
  have hkj (n : ℕ) : k n j=(n : ℤ) := by simp [k,huj]
  let K : Set (I → ℝ) := pi univ (fun _ => Icc (-1 : ℝ) 0)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hFloor (n : ℕ) : realIntegerLatticePoint (k n) - (n : ℝ) • u ∈ K := by
    intro i _hi
    change (-1 : ℝ) ≤ (k n i : ℝ)-(n : ℝ)*u i ∧ (k n i : ℝ)-(n : ℝ)*u i≤0
    have hlow : (n : ℝ)*u i < (k n i : ℝ)+1 := Int.lt_floor_add_one _
    exact ⟨by linarith only [hlow],sub_nonpos.mpr (Int.floor_le _)⟩
  let C := P '' K ∩ (B : Set ((I → ℝ) ⧸ W))
  have hC : C.Finite :=
    ((hK.image P.continuous).inter_right hB).finite (hdB.mono inter_subset_right)
  letI : Finite C := hC
  have hCmem (n : ℕ) : P (realIntegerLatticePoint (k n))∈C := by
    refine ⟨⟨realIntegerLatticePoint (k n)-(n : ℝ) • u,hFloor n,?_⟩,?_⟩
    · rw [map_sub,map_smul,hPu,smul_zero,sub_zero]
    · exact ⟨realIntegerLatticePoint (k n),hZ _,rfl⟩
  let f (n : ℕ) : C := ⟨P (realIntegerLatticePoint (k n)),hCmem n⟩
  obtain ⟨n,m,hnm,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hkNe : k n≠k m := by
    intro h
    have h' := congrFun h j
    rw [hkj,hkj] at h'
    exact hnm (by exact_mod_cast h')
  have hPnm : P (realIntegerLatticePoint (k n))=P (realIntegerLatticePoint (k m)) :=
    congrArg Subtype.val he
  refine ⟨k n-k m,sub_ne_zero.mpr hkNe,(Submodule.Quotient.mk_eq_zero W).mp ?_⟩
  change P (realIntegerLatticePoint (k n-k m))=0
  rw [realIntegerLatticePoint_sub,map_sub,hPnm,sub_self]

/-- Particularly, the full lattice plus actual nondiscreteness of a
closed subgroup guarantees a nonzero integer direction without giving
a real line witness, by the compact-sphere rounding argument. -/
theorem actual_closed_nondiscrete_full_lattice_has_integer_line
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ z : I → ℤ, realIntegerLatticePoint z∈A) (hND : ¬DiscreteTopology A) :
    ∃ z : I → ℤ, z≠0 ∧ realIntegerLatticePoint z∈fullRealLineSpace A :=
  actual_closed_lift_real_line_has_integer_line A hA hZ
    (closed_nondiscrete_subgroup_has_actual_real_line A hA hND)

#print axioms realIntegerLatticePoint_sub
#print axioms actual_closed_lift_real_line_has_integer_line
#print axioms actual_closed_nondiscrete_full_lattice_has_integer_line
end CannasHarness.Smooth.Ch27ClosedLiftLattice
