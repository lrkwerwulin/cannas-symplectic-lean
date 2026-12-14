import CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleReturnLattice
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)

/-- Literal real return times of one original point under the
book's actual restricted action. The group law is the original
cocharacter and action law, not a separately supplied period. -/
def actualBookCircleRealReturnGroup (z : Fin n → ℤ) (q : M) : AddSubgroup ℝ where
  carrier := {t | actualBookUnitCircleRealAction z (t,q) = q}
  zero_mem' := actualBookUnitCircleRealAction_zero z q
  add_mem' := by
    intro s t hs ht
    change actualBookUnitCircleRealAction z (s,q) = q at hs
    change actualBookUnitCircleRealAction z (t,q) = q at ht
    change actualBookUnitCircleRealAction z (s+t,q) = q
    rw [actualBookUnitCircleRealAction_add,ht,hs]
  neg_mem' := by
    intro t ht
    change actualBookUnitCircleRealAction z (t,q) = q at ht
    change actualBookUnitCircleRealAction z (-t,q) = q
    have he := actualBookUnitCircleRealAction_add z (-t) t q
    rw [neg_add_cancel,actualBookUnitCircleRealAction_zero,ht] at he
    exact he.symm

theorem actualBookCircleRealReturnGroup_mem_iff (z : Fin n → ℤ) (q : M) (t : ℝ) :
    t ∈ actualBookCircleRealReturnGroup z q ↔ actualBookUnitCircleRealAction z (t,q) = q := Iff.rfl

theorem actualBookCircleRealReturnGroup_one_mem (z : Fin n → ℤ) (q : M) :
    (1:ℝ) ∈ actualBookCircleRealReturnGroup z q := by
  have h1 : actualBookUnitCircleClock 1 = 1 := AddCircle.coe_period (1:ℝ)
  change actualBookUnitCircleAlong z (actualBookUnitCircleClock 1) • q = q
  rw [h1,map_one,one_smul]

theorem actualBookCircleRealReturnGroup_eq_top_iff (z : Fin n → ℤ) (q : M) :
    actualBookCircleRealReturnGroup z q = ⊤ ↔ ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q := by
  rw [AddSubgroup.eq_top_iff']
  exact actualBookUnitCircleRealAction_full_fixed_iff z q

section Reciprocity

/-- The exact least positive member of the actual real subgroup
spanned by one positive scalar, without assuming an integer phase. -/
theorem zMultiples_positiveGenerator_isLeast (d : ℝ) (hd : 0 < d) :
    IsLeast {t : ℝ | 0 < t ∧ t ∈ AddSubgroup.zmultiples d} d := by
  refine ⟨⟨hd,AddSubgroup.mem_zmultiples d⟩,?_⟩
  intro t ht
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ht.2
  have hk' : (k:ℝ)*d=t := by simpa only [zsmul_eq_mul] using hk
  have hkP : (0:ℝ) < (k:ℝ) := (mul_pos_iff_of_pos_right hd).mp (hk'.symm ▸ ht.1)
  have hkP' : (0:ℤ) < k := by exact_mod_cast hkP
  have hk1 : (1:ℤ) ≤ k := by omega
  have hk1' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
  calc
    d = 1*d := (one_mul d).symm
    _ ≤ (k:ℝ)*d := mul_le_mul_of_nonneg_right hk1' hd.le
    _ = t := hk'

/-- The stock real cyclic-subgroup dichotomy, normalized by an
actual unit return. A genuine open gap is enough: no compactness,
Hausdorff ambient action, or finite-order assumption is needed. -/
theorem actualUnitReturnLattice_of_open_gap (L : AddSubgroup ℝ) (h1 : (1:ℝ) ∈ L)
    {ε : ℝ} (hε : 0 < ε) (hGap : ∀ t ∈ Ioo 0 ε, t ∉ L) :
    ∃ m : ℕ, 0 < m ∧ L = AddSubgroup.zmultiples (1/(m:ℝ)) ∧
      IsLeast {t : ℝ | 0 < t ∧ t ∈ L} (1/(m:ℝ)) ∧ ε ≤ 1/(m:ℝ) := by
  have hn : ¬ Dense (L : Set ℝ) := by
    intro hd
    have hne : (Ioo (0:ℝ) ε).Nonempty := ⟨ε/2,by constructor <;> linarith⟩
    obtain ⟨t,ht,hL⟩ := hd.inter_open_nonempty _ isOpen_Ioo hne
    exact hGap t ht hL
  obtain ⟨d,hd⟩ := L.dense_or_cyclic.resolve_left hn
  have he : L = AddSubgroup.zmultiples d := hd.trans (AddSubgroup.zmultiples_eq_closure d).symm
  have h1d : (1:ℝ) ∈ AddSubgroup.zmultiples d := he ▸ h1
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h1d
  have hc : (k:ℝ)*d=1 := by simpa only [zsmul_eq_mul] using hk
  have hk0 : k ≠ 0 := by intro he; simp [he] at hc
  let m := k.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hk0
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ha : (m:ℝ)*|d|=1 := by
    have h := congrArg abs hc
    simpa only [abs_mul,abs_one,m,Nat.cast_natAbs,Int.cast_abs] using h
  have hD : |d| = 1/(m:ℝ) := (eq_div_iff hmR.ne').mpr ((mul_comm _ _).trans ha)
  have hL : L = AddSubgroup.zmultiples |d| := by
    rcases le_or_gt 0 d with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h,AddSubgroup.zmultiples_neg]
      exact he
  have hFinal : L = AddSubgroup.zmultiples (1/(m:ℝ)) := hD ▸ hL
  have hLeast : IsLeast {t : ℝ | 0 < t ∧ t ∈ L} (1/(m:ℝ)) := by
    rw [hFinal]
    exact zMultiples_positiveGenerator_isLeast _ (div_pos zero_lt_one hmR)
  refine ⟨m,hm,hFinal,hLeast,le_of_not_gt ?_⟩
  intro hLt
  exact hGap _ ⟨hLeast.1.1,hLt⟩ hLeast.1.2

end Reciprocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- At a true original point not fixed by the whole restricted
circle, compute the actual real return group and its genuine least
positive return, on the literal period-one clock. -/
theorem actualBookCircleRealReturnGroup_reciprocal (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (q : M) (hq : ¬ ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q) :
    ∃ m : ℕ, 0 < m ∧ actualBookCircleRealReturnGroup z q = AddSubgroup.zmultiples (1/(m:ℝ)) ∧
      IsLeast {t : ℝ | 0 < t ∧ t ∈ actualBookCircleRealReturnGroup z q} (1/(m:ℝ)) := by
  obtain ⟨ε,hε,U,_,hqU,_,hW⟩ := exists_actualBookUnitCircle_short_returns_full_fixed z hAct q
  obtain ⟨m,hm,hEq,hLeast,_⟩ := actualUnitReturnLattice_of_open_gap (actualBookCircleRealReturnGroup z q)
    (actualBookCircleRealReturnGroup_one_mem z q) hε
    (fun t ht hRet ↦ hq ((hW q hqU t ht.1 ht.2).1.mp hRet))
  exact ⟨m,hm,hEq,hLeast⟩

#print axioms actualBookCircleRealReturnGroup_mem_iff
#print axioms actualBookCircleRealReturnGroup_one_mem
#print axioms actualBookCircleRealReturnGroup_eq_top_iff
#print axioms zMultiples_positiveGenerator_isLeast
#print axioms actualUnitReturnLattice_of_open_gap
#print axioms actualBookCircleRealReturnGroup_reciprocal
end CannasHarness.Chapter28ActualBookCircleReturnLattice
