import CannasHarness.CodexAIGCChapter24WeightedCircleNorthDisk

/-! Cannas §24.5, printed p.150 / PDF158:b005. The north chart's residual
action is the faithful ordinary rotation action of ZMod k; an exact
angular-period theorem concerns the quotient map, not a quotient metric. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Real

namespace CannasHarness.Smooth.Ch24WeightedCircle

private def standardRotation (k : ℕ) : Circle :=
  Circle.exp (2 * π / (k : ℝ))

private theorem standardRotation_primitive (k : ℕ) [NeZero k] :
    IsPrimitiveRoot (standardRotation k) k := by
  apply IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) _ Circle.coe_injective
  change IsPrimitiveRoot ((standardRotation k : Circle) : ℂ) k
  unfold standardRotation
  rw [Circle.coe_exp]
  push_cast
  rw [div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp k (NeZero.ne k)

private theorem standardRotation_units_primitive (k : ℕ) [NeZero k] :
    IsPrimitiveRoot (Circle.toUnits (standardRotation k)) k :=
  IsPrimitiveRoot.coe_units_iff.mp ((standardRotation_primitive k).map_of_injective
    (f := Circle.coeHom) Circle.coe_injective)

private def rootUnitsEquiv (k : ℕ) [NeZero k] : circleRoots k ≃* rootsOfUnity k ℂ := by
  let T : circleRoots k →* rootsOfUnity k ℂ :=
    { toFun := fun g => ⟨Circle.toUnits g.val, by
        apply (mem_rootsOfUnity' k _).mpr
        change (g.val : ℂ)^k = 1
        rw [← Circle.coe_pow, g.property, Circle.coe_one]⟩
      map_one' := Subtype.ext (Circle.toUnits.map_one)
      map_mul' := fun a b => Subtype.ext (Circle.toUnits.map_mul a.val b.val) }
  refine MulEquiv.ofBijective T ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (Circle.coe_injective (congrArg (fun u : rootsOfUnity k ℂ => u.val.val) h))
  · intro u
    let g : Circle := ⟨u.val.val, mem_sphere_zero_iff_norm.2
      (Complex.norm_eq_one_of_mem_rootsOfUnity u.property)⟩
    have hg : g ^ k = 1 := by
      apply Circle.coe_eq_one.mp
      rw [Circle.coe_pow]
      exact (mem_rootsOfUnity' k u.val).mp u.property
    exact ⟨⟨g,hg⟩, Subtype.ext (Units.ext rfl)⟩

private theorem rootUnitsEquiv_val (k : ℕ) [NeZero k] (g : circleRoots k) :
    (rootUnitsEquiv k g).val.val = (g.val : ℂ) := rfl

/-- The canonical exponential realization of the residual group. -/
def cyclicRootEquiv (k : ℕ) [NeZero k] : Multiplicative (ZMod k) ≃* circleRoots k :=
  ((standardRotation_units_primitive k).zmodEquivZPowers.toMultiplicativeLeft).trans
    ((MulEquiv.subgroupCongr (standardRotation_units_primitive k).zpowers_eq).trans
      (rootUnitsEquiv k).symm)

theorem cyclicRootEquiv_exp (k : ℕ) [NeZero k] (j : ℤ) :
    ((cyclicRootEquiv k (Multiplicative.ofAdd (j : ZMod k))).val : ℂ) =
      Complex.exp (2 * π * Complex.I * j / k) := by
  rw [← rootUnitsEquiv_val k]
  change ((rootUnitsEquiv k) ((rootUnitsEquiv k).symm _)).val.val = _
  rw [MulEquiv.apply_symm_apply]
  change ((standardRotation_units_primitive k).zmodEquivZPowers
    (j : ZMod k)).toMul.val.val = _
  rw [(standardRotation_units_primitive k).zmodEquivZPowers_apply_coe_int]
  change ((Circle.toUnits (standardRotation k) ^ j : ℂˣ) : ℂ) = _
  rw [← map_zpow]
  change ((standardRotation k ^ j : Circle) : ℂ) = _
  unfold standardRotation
  rw [← Circle.exp_zsmul, Circle.coe_exp]
  push_cast
  congr 1
  ring

/-- The action of ZMod k, written multiplicatively for MulAction. -/
instance sliceCyclicAction (k : ℕ) [NeZero k] (ξ : ℝ) :
    MulAction (Multiplicative (ZMod k)) (SliceDisk ξ) :=
  MulAction.compHom _ (cyclicRootEquiv k).toMonoidHom

theorem sliceCyclicAction_rotate (k : ℕ) [NeZero k] (ξ : ℝ) (j : ℤ) (w : SliceDisk ξ) :
    ((Multiplicative.ofAdd (j : ZMod k)) • w).val =
      Complex.exp (2 * π * Complex.I * j / k) * w.val := by
  change ((cyclicRootEquiv k (Multiplicative.ofAdd (j : ZMod k))).val : ℂ) * w.val = _
  rw [cyclicRootEquiv_exp]

theorem sliceCyclicAction_fixed_iff (k : ℕ) [NeZero k] (ξ : ℝ)
    (g : Multiplicative (ZMod k)) (w : SliceDisk ξ) :
    g • w = w ↔ g = 1 ∨ w.val = 0 := by
  change (cyclicRootEquiv k g) • w = w ↔ _
  rw [sliceRootAction_fixed_iff, ← (cyclicRootEquiv k).map_one,
    (cyclicRootEquiv k).injective.eq_iff]

theorem sliceCyclicAction_faithful (k : ℕ) [NeZero k] (ξ : ℝ) (hξ : ξ < 0) :
    FaithfulSMul (Multiplicative (ZMod k)) (SliceDisk ξ) := by
  have hr : 0 < -ξ := neg_pos.mpr hξ
  let w : SliceDisk ξ := ⟨(Real.sqrt (-ξ) : ℂ), by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr.le]
    linarith⟩
  have hw : w.val ≠ 0 := by
    change (Real.sqrt (-ξ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  constructor
  intro g h hh
  have he := congrArg Subtype.val (hh w)
  change ((cyclicRootEquiv k g).val : ℂ) * w.val =
    ((cyclicRootEquiv k h).val : ℂ) * w.val at he
  exact (cyclicRootEquiv k).injective (Subtype.ext (Subtype.ext (mul_right_cancel₀ hw he)))

/-- Transport preserves the actual orbit relation, not just the number of rotations. -/
theorem sliceCyclicAction_orbitRel_iff (k : ℕ) [NeZero k] (ξ : ℝ) (w v : SliceDisk ξ) :
    MulAction.orbitRel (Multiplicative (ZMod k)) (SliceDisk ξ) w v ↔
      MulAction.orbitRel (circleRoots k) (SliceDisk ξ) w v := by
  change (∃ g : Multiplicative (ZMod k), g • v = w) ↔
    (∃ g : circleRoots k, g • v = w)
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨cyclicRootEquiv k g,hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨a,rfl⟩ := (cyclicRootEquiv k).surjective g
    exact ⟨a,hg⟩

/-- Ordinary finite cyclic rotation quotient, with the already checked actual
north chart topology transported along equality of orbit relations. -/
def cyclicDiskHomeomorphOrbitOpen (k : ℕ) [NeZero k] (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod k)) (SliceDisk ξ) ≃ₜ
      weightedNorthOpen k hk ξ hξ :=
  (Homeomorph.Quotient.congrRight (sliceCyclicAction_orbitRel_iff k ξ)).trans
    (rootDiskHomeomorphOrbitOpen k hk ξ hξ)

/-- Rotation by a real angle in the north gauge disk, before taking the quotient. -/
def rotateSliceDisk (ξ θ : ℝ) (w : SliceDisk ξ) : SliceDisk ξ :=
  ⟨(Circle.exp θ : ℂ) * w.val, by
    rw [map_mul, Circle.normSq_coe, one_mul]
    exact w.property⟩

/-- The exact angular period group of a noncentral north orbit, as measured by
the ordinary rotation parameter on the gauge disk. No metric is involved. -/
theorem northChart_angle_recurrence (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) (θ : ℝ) :
    rootDiskHomeomorphOrbitOpen k hk ξ hξ
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)) (rotateSliceDisk ξ θ w)) =
    rootDiskHomeomorphOrbitOpen k hk ξ hξ
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)) w) ↔
      ∃ m : ℤ, θ = (m : ℝ) * (2 * π / (k : ℝ)) := by
  rw [(rootDiskHomeomorphOrbitOpen k hk ξ hξ).injective.eq_iff, Quotient.eq]
  change (∃ g : circleRoots k, g • w = rotateSliceDisk ξ θ w) ↔ _
  have hp : (∃ g : circleRoots k, g • w = rotateSliceDisk ξ θ w) ↔ (Circle.exp θ)^k = 1 := by
    constructor
    · rintro ⟨g,hg⟩
      have he := congrArg Subtype.val hg
      change (g.val : ℂ) * w.val = (Circle.exp θ : ℂ) * w.val at he
      have he' : g.val = Circle.exp θ := Subtype.ext (mul_right_cancel₀ hw he)
      rw [← he']
      exact g.property
    · intro h
      exact ⟨⟨Circle.exp θ,h⟩,rfl⟩
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [hp, ← Circle.exp_nsmul, Circle.exp_eq_one]
  simp only [nsmul_eq_mul]
  apply exists_congr
  intro m
  rw [← mul_div_assoc, eq_div_iff hn, mul_comm θ]

#print axioms cyclicRootEquiv
#print axioms cyclicRootEquiv_exp
#print axioms sliceCyclicAction_rotate
#print axioms sliceCyclicAction_fixed_iff
#print axioms sliceCyclicAction_faithful
#print axioms sliceCyclicAction_orbitRel_iff
#print axioms cyclicDiskHomeomorphOrbitOpen
#print axioms northChart_angle_recurrence
end CannasHarness.Smooth.Ch24WeightedCircle
