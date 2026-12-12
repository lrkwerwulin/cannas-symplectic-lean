import CannasHarness.Chapter13ActualHomework9Pairing
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def BookComplements (L₀ : Submodule ℝ V) := {L : Submodule ℝ V // IsCompl L₀ L}

def bookGraphVector (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ] L₀) : R.1→ₗ[ℝ] V :=
  (L₀.prodEquivOfIsCompl R.1 R.2).toLinearMap.comp (S.prod LinearMap.id)

theorem bookGraphVector_apply (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ] L₀) (x : R.1) :
    bookGraphVector L₀ R S x=(S x : V)+(x : V) := rfl

def bookGraphSubmodule (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ] L₀) : Submodule ℝ V :=
  LinearMap.range (bookGraphVector L₀ R S)

theorem bookGraphSubmodule_mem_iff (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ] L₀) (x : V) :
    x∈bookGraphSubmodule L₀ R S ↔ ∃ w : R.1, (S w : V)+(w : V)=x :=
  Iff.rfl

theorem bookGraphSubmodule_isCompl (L₀ : Submodule ℝ V) (R : BookComplements L₀)
    (S : R.1→ₗ[ℝ] L₀) : IsCompl L₀ (bookGraphSubmodule L₀ R S) := by
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro x hx hG
    obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hG
    have he : E (S w,w)=E (⟨x,hx⟩,0) := by
      change bookGraphVector L₀ R S w=(x : V)+((0 : R.1) : V)
      rw [Submodule.coe_zero,add_zero]
      exact hw
    have hwz : w=0 :=
      congrArg (Prod.snd : L₀×R.1→R.1) (E.injective he)
    rw [hwz,map_zero] at hw
    exact hw.symm
  · apply top_unique
    intro x _
    obtain ⟨⟨a,w⟩,rfl⟩ := E.surjective x
    refine Submodule.mem_sup.mpr ⟨(a-S w : L₀),(a-S w).property,
      bookGraphVector L₀ R S w,LinearMap.mem_range.mpr ⟨w,rfl⟩,?_⟩
    change (a : V)-(S w : V)+((S w : V)+(w : V))=(a : V)+(w : V)
    abel

theorem bookGraphSubmodule_injective (L₀ : Submodule ℝ V) (R : BookComplements L₀) :
    Injective (bookGraphSubmodule L₀ R) := by
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  intro S T h
  apply LinearMap.ext
  intro w
  have hx : bookGraphVector L₀ R S w∈bookGraphSubmodule L₀ R T :=
    h ▸ LinearMap.mem_range.mpr ⟨w,rfl⟩
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hx
  have hc : (T z,z)=(S w,w) := E.injective hz
  have hzw : z=w := congrArg (Prod.snd : L₀×R.1→R.1) hc
  subst z
  exact (congrArg (Prod.fst : L₀×R.1→L₀) hc).symm

def bookComplementReferenceProjection (L₀ : Submodule ℝ V) (R L : BookComplements L₀) :
    L.1→ₗ[ℝ] R.1 :=
  (LinearMap.snd ℝ L₀ R.1).comp ((L₀.prodEquivOfIsCompl R.1 R.2).symm.toLinearMap.comp L.1.subtype)

theorem bookComplementReferenceProjection_bijective (L₀ : Submodule ℝ V)
    (R L : BookComplements L₀) :
    Bijective (bookComplementReferenceProjection L₀ R L) := by
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  let F := L₀.prodEquivOfIsCompl L.1 L.2
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have he : (E.symm (x : V)).2=0 := LinearMap.mem_ker.mp hx
    have hx₀ : (x : V)∈L₀ :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero L₀ R.1 R.2).mp he
    exact Subtype.ext ((Submodule.disjoint_def.mp L.2.disjoint) (x : V) hx₀ x.property)
  · intro w
    let p := F.symm (w : V)
    refine ⟨p.2,?_⟩
    have he : (p.1 : V)+(p.2 : V)=(w : V) := F.apply_symm_apply w
    have hp := congrArg (fun z : V => (E.symm z).2) he
    change (E.symm ((p.1 : V)+(p.2 : V))).2=(E.symm (w : V)).2 at hp
    rw [map_add,Submodule.prodEquivOfIsCompl_symm_apply_left,
      Submodule.prodEquivOfIsCompl_symm_apply_right] at hp
    change 0+(E.symm (p.2 : V)).2=w at hp
    rw [zero_add] at hp
    exact hp

/-- Actual restriction of the projection to the second component,
from any complementary subspace to the fixed reference complement. -/
def bookComplementReferenceEquiv (L₀ : Submodule ℝ V) (R L : BookComplements L₀) :
    L.1≃ₗ[ℝ]R.1 :=
  LinearEquiv.ofBijective (bookComplementReferenceProjection L₀ R L)
    (bookComplementReferenceProjection_bijective L₀ R L)

def bookComplementGraphSlope (L₀ : Submodule ℝ V) (R L : BookComplements L₀) :
    R.1→ₗ[ℝ]L₀ :=
  (LinearMap.fst ℝ L₀ R.1).comp
    ((L₀.prodEquivOfIsCompl R.1 R.2).symm.toLinearMap.comp
      (L.1.subtype.comp (bookComplementReferenceEquiv L₀ R L).symm.toLinearMap))

theorem bookComplementGraphSlope_vector (L₀ : Submodule ℝ V) (R L : BookComplements L₀) (w : R.1) :
    bookGraphVector L₀ R (bookComplementGraphSlope L₀ R L) w =
      ((bookComplementReferenceEquiv L₀ R L).symm w : V) := by
  let E := L₀.prodEquivOfIsCompl R.1 R.2
  let F := bookComplementReferenceEquiv L₀ R L
  apply E.symm.injective
  change E.symm (E (bookComplementGraphSlope L₀ R L w,w))=
    E.symm (F.symm w : V)
  rw [E.symm_apply_apply]
  exact Prod.ext rfl (F.apply_symm_apply w).symm

theorem bookComplementGraphSlope_range (L₀ : Submodule ℝ V) (R L : BookComplements L₀) :
    bookGraphSubmodule L₀ R (bookComplementGraphSlope L₀ R L)=L.1 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hx
    rw [bookComplementGraphSlope_vector]
    exact ((bookComplementReferenceEquiv L₀ R L).symm w).property
  · intro x hx
    let F := bookComplementReferenceEquiv L₀ R L
    obtain ⟨w,hw⟩ := F.symm.surjective (⟨x,hx⟩ : L.1)
    apply LinearMap.mem_range.mpr
    refine ⟨w,?_⟩
    rw [bookComplementGraphSlope_vector]
    exact congrArg Subtype.val hw

#print axioms bookGraphSubmodule_isCompl
#print axioms bookComplementReferenceEquiv
#print axioms bookComplementGraphSlope_range
end CannasHarness.Smooth.HW09ActualPsi
