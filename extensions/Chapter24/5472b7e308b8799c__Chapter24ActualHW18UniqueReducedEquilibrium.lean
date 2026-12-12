import CannasHarness.Chapter24ActualHW18ReducedHamiltonEquations
import CannasHarness.Chapter24ActualHW18HeightTurningInterval

/-! Homework 18 (8), uniqueness of the equilibrium on the actual
nonzero-momentum orbit space, and the exact southern balance relation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
namespace CannasHarness.Smooth.Ch24HW18

theorem sphericalHeightPotentialSlope_strictMono (j : ℝ) (hj : j ≠ 0) :
    StrictMonoOn (sphericalHeightPotentialSlope j) (Ioo (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro z hz
    exact (sphericalHeightPotentialSlope_derivative j ⟨z,hz⟩).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    rw [(sphericalHeightPotentialSlope_derivative j ⟨z,hz⟩).deriv]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hj) (by nlinarith [sq_nonneg z]))
      (pow_pos (axialRadicand_positive ⟨z,hz⟩) _)

theorem sphericalHeightPotentialSlope_eq_zero_at_minimum (j : ℝ) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1)
    (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1 : ℝ) 1) c) :
    sphericalHeightPotentialSlope j c = 0 :=
  (hm.isLocalMin (isOpen_Ioo.mem_nhds hc)).hasDerivAt_eq_zero
    (sphericalEffectiveHeightPotential_derivative j ⟨c,hc⟩)

theorem sphericalHeightPotentialSlope_unique_zero (j : ℝ) (hj : j ≠ 0) :
    ∃! c : ℝ, c ∈ Ioo (-1 : ℝ) 1 ∧ sphericalHeightPotentialSlope j c = 0 := by
  obtain ⟨c,⟨hc,hmin⟩,_⟩ := sphericalEffectiveHeightPotential_uniqueMinimum j hj
  have hzero := sphericalHeightPotentialSlope_eq_zero_at_minimum j hc hmin
  refine ⟨c,⟨hc,hzero⟩,?_⟩
  intro z hz
  exact (sphericalHeightPotentialSlope_strictMono j hj).injOn hz.1 hc (hz.2.trans hzero.symm)

theorem sphericalEquilibriumHeight_is_southern (j : ℝ) (z : AxialHeightDomain)
    (hz : sphericalHeightPotentialSlope j z.val = 0) : z.val < 0 := by
  by_contra H
  have h0 : 0 ≤ z.val := le_of_not_gt H
  have hterm : 0 ≤ j^2*z.val/(1-z.val^2)^2 :=
    div_nonneg (mul_nonneg (sq_nonneg j) h0) (sq_nonneg _)
  have hh : 1+j^2*z.val/(1-z.val^2)^2 = 0 := hz
  linarith

theorem sphericalEquilibriumHeight_balance (j : ℝ) (z : AxialHeightDomain)
    (hz : sphericalHeightPotentialSlope j z.val = 0) :
    j^2*z.val + (1-z.val^2)^2 = 0 := by
  have hh : 1+j^2*z.val/(1-z.val^2)^2 = 0 := hz
  have hr : (1-z.val^2)^2 ≠ 0 := pow_ne_zero _ (axialRadicand_positive z).ne'
  have h : j^2*z.val/(1-z.val^2)^2 = -1 := by linarith
  have hb := (div_eq_iff hr).1 h
  linarith

def IsActualReducedPendulumEquilibrium {j : ℝ} (hj : j ≠ 0) (q : ActualPendulumOrbit j) : Prop :=
  actualPendulumReducedHamiltonianVector hj q = 0

theorem actualReducedPendulumEquilibrium_coordinates {j : ℝ} (hj : j ≠ 0) (q : ActualPendulumOrbit j) :
    IsActualReducedPendulumEquilibrium hj q ↔
      let p := actualPendulumReducedHeightMomentum hj q
      p.2 = 0 ∧ sphericalHeightPotentialSlope j p.1.val = 0 := by
  let p := actualPendulumReducedHeightMomentum hj q
  let z := p.1.val
  let k := p.2
  change ((1-z^2)*k,z*k^2-sphericalHeightPotentialSlope j z) = (0 : PendulumReducedModel) ↔
     k = 0 ∧ sphericalHeightPotentialSlope j z = 0
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (1-z^2)*k = 0 at h₁
    change z*k^2-sphericalHeightPotentialSlope j z = 0 at h₂
    have hk : k = 0 := (mul_eq_zero.mp h₁).resolve_left (axialRadicand_positive p.1).ne'
    refine ⟨hk,?_⟩
    rw [hk] at h₂
    linarith
  · rintro ⟨hk,hz⟩
    rw [hk,hz]
    apply Prod.ext <;> norm_num

theorem actualReducedPendulum_uniqueEquilibrium {j : ℝ} (hj : j ≠ 0) :
    ∃! q : ActualPendulumOrbit j, IsActualReducedPendulumEquilibrium hj q := by
  obtain ⟨c,⟨hc,hc0⟩,hunique⟩ := sphericalHeightPotentialSlope_unique_zero j hj
  let t : AxialHeightDomain := ⟨c,hc⟩
  let E := actualPendulumReducedHeightMomentum hj
  let q := E.symm (t,0)
  have heq : E q = (t,0) := E.apply_symm_apply _
  refine ⟨q,(actualReducedPendulumEquilibrium_coordinates hj q).2 ?_,?_⟩
  · change (E q).2 = 0 ∧ sphericalHeightPotentialSlope j (E q).1.val = 0
    rw [heq]
    exact ⟨rfl,hc0⟩
  · intro q' h
    have hp := (actualReducedPendulumEquilibrium_coordinates hj q').1 h
    change (E q').2 = 0 ∧ sphericalHeightPotentialSlope j (E q').1.val = 0 at hp
    apply E.injective
    rw [heq]
    exact Prod.ext (Subtype.ext (hunique _ ⟨(E q').1.property,hp.2⟩)) hp.1

theorem actualReducedPendulumEquilibrium_south_balance {j : ℝ} (hj : j ≠ 0) (q : ActualPendulumOrbit j)
    (hq : IsActualReducedPendulumEquilibrium hj q) :
    let p := actualPendulumReducedHeightMomentum hj q
    p.1.val < 0 ∧ p.2 = 0 ∧ j^2*p.1.val+(1-p.1.val^2)^2=0 := by
  have h := (actualReducedPendulumEquilibrium_coordinates hj q).1 hq
  exact ⟨sphericalEquilibriumHeight_is_southern j _ h.2,h.1,sphericalEquilibriumHeight_balance j _ h.2⟩

#print axioms sphericalHeightPotentialSlope_unique_zero
#print axioms actualReducedPendulumEquilibrium_coordinates
#print axioms actualReducedPendulum_uniqueEquilibrium
#print axioms actualReducedPendulumEquilibrium_south_balance
end CannasHarness.Smooth.Ch24HW18
