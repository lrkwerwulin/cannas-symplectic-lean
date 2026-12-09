import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Order.Archimedean

open Set
noncomputable section

namespace CannasHarness.NativeDelzant

/-- Every nonzero closed additive subgroup contains a nonzero finite-order
element. The closedness is in the actual ambient topology. -/
def ClosedSubgroupHasTorsion (A : Type*) [AddGroup A] [TopologicalSpace A] : Prop :=
  ∀ S : AddSubgroup A, IsClosed (S : Set A) →
    (∃ x ∈ S, x ≠ 0) → ∃ t ∈ S, t ≠ 0 ∧ IsOfFinAddOrder t

/-- Use the actual inverse image in ℝ. A closed proper inverse image is
cyclic; its generator has finite order modulo the period. -/
theorem closedSubgroupHasTorsion_circle : ClosedSubgroupHasTorsion (AddCircle (1 : ℝ)) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro S hS hnon
  let T := S.comap q
  have hT : IsClosed (T : Set ℝ) := hS.preimage (AddCircle.continuous_mk' 1)
  have hperiod : (1 : ℝ) ∈ T := by
    change ((1 : ℝ) : AddCircle (1 : ℝ)) ∈ S
    rw [AddCircle.coe_period]
    exact S.zero_mem
  rcases T.dense_or_cyclic with h | ⟨a, ha⟩
  · have ht : (T : Set ℝ) = Set.univ := hT.closure_eq.symm.trans h.closure_eq
    let τ : AddCircle (1 : ℝ) := ((1 / (2 : ℕ) : ℝ) : AddCircle (1 : ℝ))
    have hτ : addOrderOf τ = 2 := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (by decide)
    refine ⟨τ, ?_, ?_, addOrderOf_pos_iff.mp (by rw [hτ]; decide)⟩
    · change (1 / (2 : ℕ) : ℝ) ∈ T
      rw [show (1 / (2 : ℕ) : ℝ) ∈ T ↔ (1 / (2 : ℕ) : ℝ) ∈ (T : Set ℝ) from Iff.rfl, ht]
      trivial
    · intro hz
      rw [hz, addOrderOf_zero] at hτ
      contradiction
  · rw [← AddSubgroup.zmultiples_eq_closure] at ha
    have hgen : a ∈ T := ha ▸ AddSubgroup.mem_zmultiples a
    have hperiod' : (1 : ℝ) ∈ AddSubgroup.zmultiples a := ha ▸ hperiod
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hperiod'
    have hnn : n ≠ 0 := by
      intro hz
      rw [hz, zero_zsmul] at hn
      exact zero_ne_one hn
    have hfin : IsOfFinAddOrder (q a) := isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨n, hnn, calc
        n • q a = q (n • a) := (q.map_zsmul n a).symm
        _ = q 1 := congrArg q hn
        _ = 0 := AddCircle.coe_period (1 : ℝ)⟩
    refine ⟨q a, hgen, ?_, hfin⟩
    intro hz
    obtain ⟨x, hx, hx0⟩ := hnon
    have hsur : Function.Surjective q := (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))
    obtain ⟨y, hxy⟩ := hsur x
    have hy : y ∈ T := show q y ∈ S from hxy ▸ hx
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ▸ hy)
    exact hx0 (by rw [← hxy, ← hm, map_zsmul, hz, zsmul_zero])

/-- The property is closed under binary products of compact Hausdorff
groups. A nonzero projection kernel gives a circle-factor witness;
otherwise a finite-order element of the closed projected subgroup lifts
to a finite-order element because the projection is injective there. -/
theorem closedSubgroupHasTorsion_prod {A B : Type*} [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] (hA : ClosedSubgroupHasTorsion A)
    (hB : ClosedSubgroupHasTorsion B) : ClosedSubgroupHasTorsion (A × B) := by
  intro S hS hn
  let j : B →+ A × B := AddMonoidHom.inr A B
  let p : A × B →+ A := AddMonoidHom.fst A B
  let K := S.comap j
  have hK : IsClosed (K : Set B) := hS.preimage (continuous_const.prodMk continuous_id)
  by_cases hk : ∃ b ∈ K, b ≠ 0
  · obtain ⟨b, hb, hb0, hbfin⟩ := hB K hK hk
    refine ⟨j b, hb, fun h => hb0 ?_, ?_⟩
    · exact congrArg Prod.snd h
    · obtain ⟨n, hn, hbz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hbfin
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hbz, map_zero]⟩
  have hp : ∀ x ∈ S, p x = 0 → x = 0 := by
    rintro ⟨a,b⟩ hab ha
    change a = 0 at ha
    subst a
    by_contra hab0
    exact hk ⟨b, hab, fun hb0 => hab0 (Prod.ext rfl hb0)⟩
  let U := S.map p
  have hu : IsClosed (U : Set A) :=
    (hS.isCompact.image continuous_fst).isClosed
  obtain ⟨x, hx, hx0⟩ := hn
  have hpx : p x ≠ 0 := fun h => hx0 (hp x hx h)
  obtain ⟨a, ha, ha0, haf⟩ := hA U hu ⟨p x, ⟨x, hx, rfl⟩, hpx⟩
  obtain ⟨t, ht, hpt⟩ := ha
  refine ⟨t, ht, (fun h => ha0 (by rw [← hpt, h, map_zero])), ?_⟩
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp haf
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hp _ (S.nsmul_mem ht n) ?_⟩
  rwa [map_nsmul, hpt]

private theorem closedSubgroupHasTorsion_of_addEquiv {A B : Type*}
    [AddGroup A] [AddGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [T2Space B] (e : A ≃+ B) (he : Continuous e)
    (hB : ClosedSubgroupHasTorsion B) : ClosedSubgroupHasTorsion A := by
  intro S hS hx
  let J := S.map e.toAddMonoidHom
  have hJ : IsClosed (J : Set B) := (hS.isCompact.image he).isClosed
  obtain ⟨x,hx,hx0⟩ := hx
  obtain ⟨b,hb,hb0,hbf⟩ := hB J hJ
    ⟨e x, ⟨x,hx,rfl⟩, fun h => hx0 (e.injective (h.trans e.map_zero.symm))⟩
  obtain ⟨a,ha,hab⟩ := hb
  refine ⟨a,ha,fun h => hb0 (hab.symm.trans (h ▸ e.map_zero)),?_⟩
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hbf
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,e.injective ?_⟩
  rw [map_nsmul,show e a = b from hab,e.map_zero,hz]

private def torusHeadTail (n : ℕ) :
    (Fin (n+1) → AddCircle (1 : ℝ)) ≃+
      (AddCircle (1 : ℝ) × (Fin n → AddCircle (1 : ℝ))) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n+1) => AddCircle (1 : ℝ))).symm
  map_add' _ _ := rfl

/-- Every nontrivial closed subgroup of a genuine finite product
of unit circles contains a nontrivial torsion point. -/
theorem closedSubgroupHasTorsion_fin_torus (n : ℕ) :
    ClosedSubgroupHasTorsion (Fin n → AddCircle (1 : ℝ)) := by
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  induction n with
  | zero =>
    rintro S _ ⟨x, _, hx⟩
    exact (hx (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    refine closedSubgroupHasTorsion_of_addEquiv (torusHeadTail n) ?_
      (closedSubgroupHasTorsion_prod closedSubgroupHasTorsion_circle ih)
    have h : Continuous (fun f : Fin (n+1) → AddCircle (1 : ℝ) =>
      (f 0, fun i : Fin n => f i.succ)) :=
      (continuous_apply 0).prodMk (continuous_pi fun i : Fin n => continuous_apply i.succ)
    exact h

end CannasHarness.NativeDelzant
