import CannasHarness.CannasSix.Ch18.DiscreteRealPeriodSubgroup
import CannasHarness.CannasSix.Ch18.StandardPeriodCylinder

/-! Full topological and affine cylinder conclusion for every actual
discrete subgroup of the real acting space, with the original period
convention of Cannas da Silva Lemma 18.11. This is the lattice/topological
stage, independent of the analytical construction of the joint action. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch18StandardPeriods

private def periodQuotientCongr
    {n k : ℕ} (H : AddSubgroup (EC n)) (L : EC n ≃L[ℝ] TimeProduct (n - k) k)
    (hL : ∀ x : EC n, x ∈ H ↔ L x ∈ (standardPeriodMap (n - k) k).ker) :
    EC n ⧸ H ≃ₜ TimeProduct (n - k) k ⧸ (standardPeriodMap (n - k) k).ker := by
  let K := (standardPeriodMap (n - k) k).ker
  let A := L.toLinearEquiv.toAddEquiv
  have hmap : H.map (↑A) = K := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (hL u).mp hu
    · intro hx
      obtain ⟨u,rfl⟩ := L.surjective x
      exact ⟨u,(hL u).mpr hx,rfl⟩
  let e := (QuotientAddGroup.congr H K A hmap).toEquiv
  let πH : EC n → EC n ⧸ H := QuotientAddGroup.mk
  let πK : TimeProduct (n - k) k → TimeProduct (n - k) k ⧸ K := QuotientAddGroup.mk
  have he (x : EC n) : e (πH x) = πK (L x) := by
    rfl
  have hcomp : (e : (EC n ⧸ H) → (TimeProduct (n - k) k ⧸ K)) ∘ πH = πK ∘ L :=
    funext he
  have hc : Continuous e := (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr
    (hcomp.symm ▸ QuotientAddGroup.continuous_mk.comp L.continuous)
  apply e.toHomeomorphOfContinuousOpen hc
  intro U hU
  have hU' : e '' U = (πK ∘ L) '' (πH ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective u
      exact ⟨v,hu,(he v).symm⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨πH v,hv,he v⟩
  rw [hU']
  have hK : IsOpenMap πK := QuotientAddGroup.isOpenMap_coe
  exact (hK.comp L.toHomeomorph.isOpenMap) _ (hU.preimage QuotientAddGroup.continuous_mk)

private theorem periodQuotientCongr_mk
    {n k : ℕ} (H : AddSubgroup (EC n)) (L : EC n ≃L[ℝ] TimeProduct (n - k) k)
    (hL : ∀ x : EC n, x ∈ H ↔ L x ∈ (standardPeriodMap (n - k) k).ker)
    (x : EC n) :
    periodQuotientCongr H L hL (QuotientAddGroup.mk x) = QuotientAddGroup.mk (L x) :=
  rfl

/-- Every actual discrete subgroup quotient has the original
Euclidean-times-torus coordinates. Their translations respect one
common real linear change of the original acting variables. -/
theorem discretePeriodSubgroup_cylinder (n : ℕ) (H : AddSubgroup (EC n)) [DiscreteTopology H] :
    ∃ k ≤ n, ∃ (L : EC n ≃L[ℝ] TimeProduct (n - k) k) (e : EC n ⧸ H ≃ₜ CylinderOfAngles n k),
      ∀ v w : EC n,
        e (QuotientAddGroup.mk (v + w)) = translateAngles (L v) (e (QuotientAddGroup.mk w)) := by
  obtain ⟨k,hk,L,hL⟩ := discretePeriodSubgroup_normalize n H
  let Q := periodQuotientCongr H L hL
  let C := quotientStandardPeriodCylinder n k
  refine ⟨k,hk,L,Q.trans C,?_⟩
  intro v w
  change C (Q (QuotientAddGroup.mk (v + w))) =
    translateAngles (L v) (C (Q (QuotientAddGroup.mk w)))
  rw [show Q (QuotientAddGroup.mk (v + w)) = QuotientAddGroup.mk (L (v + w))
    from periodQuotientCongr_mk H L hL (v + w)]
  rw [show Q (QuotientAddGroup.mk w) = QuotientAddGroup.mk (L w) from periodQuotientCongr_mk H L hL w]
  rw [map_add]
  exact quotientStandardPeriodCylinder_mk_add n k (L v) (L w)

end CannasHarness.Smooth.Ch18StandardPeriods
