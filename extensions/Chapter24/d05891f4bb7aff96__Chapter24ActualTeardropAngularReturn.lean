import CannasHarness.Chapter24ActualTeardropNormalJet

/-! Minimal angular return in the actual normal orbit quotient of the
(k,1) teardrop slice. This is a real-angle computation, not an intrinsic
length or a metric statement about the ambient reduced space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropAngularReturn
open Set Function
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice

abbrev weights (k : ℕ) : Fin 2 → ℕ := ![k,1]
abbrev Normal := Remaining (0 : Fin 2)
abbrev Residual (k : ℕ) := RealResidual (weights k) (0 : Fin 2)

private theorem other_eq_one (j : {i : Fin 2 // i ≠ 0}) : j.val = 1 := by
  apply Fin.ext
  change j.val.val = 1
  have hn : j.val.val ≠ 0 := fun h => j.property (Fin.ext h)
  have hlt := j.val.isLt
  omega

private theorem weight_other (k : ℕ) (j : {i : Fin 2 // i ≠ 0}) : weights k j.val = 1 := by
  rw [other_eq_one]
  simp [weights]

/-- Same original residual action, extended to the actual full normal tangent
space by the linear transverse motion in the accepted positive-pivot slice. -/
@[reducible] def normalAction (k : ℕ) : MulAction (Residual k) Normal where
  smul g v := transverseRotate (weights k) 0 g.val v
  one_smul v := by
    funext j
    letI := weightedAction (weights k)
    have h := congrFun (one_smul RadianGroup (putPivot (0:Fin 2) 0 v)) j.val
    change circlePhase (weights k j.val • (0 : Radian)) *
      putPivot (0:Fin 2) 0 v j.val = putPivot (0:Fin 2) 0 v j.val at h
    rw [putPivot_other _ _ j.property] at h
    exact h
  mul_smul g h v := by
    funext j
    letI := weightedAction (weights k)
    have he := congrFun (mul_smul g.val h.val (putPivot (0:Fin 2) 0 v)) j.val
    change circlePhase (weights k j.val • Multiplicative.toAdd (g.val*h.val)) *
      putPivot (0:Fin 2) 0 v j.val =
      circlePhase (weights k j.val • Multiplicative.toAdd g.val) *
        (circlePhase (weights k j.val • Multiplicative.toAdd h.val) *
          putPivot (0:Fin 2) 0 v j.val) at he
    rw [putPivot_other _ _ j.property] at he
    exact he

/-- This group action is literally the native normal derivative of the
original transverse motion, not only a group with the same weights. -/
theorem normalAction_eq_native_fderiv (k : ℕ) (g : Residual k) (v : Normal) :
    letI := normalAction k
    g • v = fderiv ℝ (transverseRotate (weights k) 0 (g : RadianGroup)) 0 v := by
  letI := normalAction k
  change transverseRotate (weights k) 0 (g : RadianGroup) v = _
  rw [(Chapter24ActualTeardropNormalJet.actualResidualNormal_hasFDerivAt
    (weights k) 0 (g : RadianGroup)).fderiv]
  rfl

abbrev NormalQuotient (k : ℕ) :=
  letI := normalAction k
  Quotient (MulAction.orbitRel (Residual k) Normal)

/-- Literal unit vector at real angle t in the only remaining complex coordinate. -/
def normalRay (t : ℝ) : Normal := fun _ => circlePhase (t : Radian)

theorem normalRay_unit (t : ℝ) (j : {i : Fin 2 // i ≠ 0}) :
    ‖normalRay t j‖ = 1 :=
  norm_circlePhase (t : Radian)

def normalRayClass (k : ℕ) (t : ℝ) : NormalQuotient k := by
  letI := normalAction k
  exact Quotient.mk (MulAction.orbitRel (Residual k) Normal) (normalRay t)

private theorem phase_injective : Injective circlePhase := by
  intro a b
  refine QuotientAddGroup.induction_on a (fun r => ?_)
  refine QuotientAddGroup.induction_on b (fun s => ?_)
  change circlePhase (r : Radian) = circlePhase (s : Radian) → (r : Radian) = (s : Radian)
  intro h
  rw [circlePhase_cast,circlePhase_cast,Complex.exp_eq_exp_iff_exp_sub_eq_one,
    ← sub_mul,← Complex.ofReal_sub,Complex.exp_eq_one_iff] at h
  obtain ⟨m,hm⟩ := h
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  refine ⟨m,?_⟩
  have he := congrArg Complex.im hm
  simpa [Complex.mul_I_im,← mul_assoc,zsmul_eq_mul,Complex.mul_re] using he.symm

private theorem actual_normalRay_zero : normalRay 0 = fun _ => (1 : ℂ) := by
  funext j
  change circlePhase ((0 : ℝ) : Radian) = 1
  rw [circlePhase_cast,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

/-- Quotient equality for actual unit normal rays is the residual torsion condition
on the actual original AddCircle(2π), with no assumed real return period. -/
theorem actualNormalRayClass_eq_zero_iff_torsion (k : ℕ) (t : ℝ) :
    normalRayClass k t = normalRayClass k 0 ↔ k • (t : Radian) = 0 := by
  letI := normalAction k
  change (Quotient.mk (MulAction.orbitRel (Residual k) Normal) (normalRay t) =
    Quotient.mk (MulAction.orbitRel (Residual k) Normal) (normalRay 0)) ↔ _
  constructor
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    let j : {i : Fin 2 // i ≠ 0} := ⟨1,by decide⟩
    have hp := congrFun hg j
    change circlePhase (weights k j.val • Multiplicative.toAdd g.val) *
        normalRay 0 j = circlePhase (t : Radian) at hp
    rw [weight_other,one_nsmul,actual_normalRay_zero,mul_one] at hp
    have hAngle := phase_injective hp
    have hMem := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp g.property)
    change (weights k 0) • Multiplicative.toAdd g.val = 0 at hMem
    rw [hAngle] at hMem
    simpa [weights] using hMem
  · intro ht
    let g₀ : RadianGroup := Multiplicative.ofAdd (t : Radian)
    have hmem : g₀ ∈ Residual k := by
      apply MonoidHom.mem_ker.mpr
      change Multiplicative.ofAdd (weights k 0 • (t : Radian)) = Multiplicative.ofAdd (0 : Radian)
      simp [weights,ht]
    let g : Residual k := ⟨g₀,hmem⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨g,?_⟩
    funext j
    change circlePhase (weights k j.val • (t : Radian)) * normalRay 0 j = circlePhase (t : Radian)
    rw [weight_other,one_nsmul,actual_normalRay_zero,mul_one]

/-- All real angular returns, not just angles in a chosen fundamental interval. -/
theorem actualNormalAngularReturn_iff (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    normalRayClass k t = normalRayClass k 0 ↔ ∃ m : ℤ, t = (m : ℝ)*(2*Real.pi/(k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [actualNormalRayClass_eq_zero_iff_torsion,← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul,nsmul_eq_mul] at hm
    rw [← mul_div_assoc,eq_div_iff hkR.ne']
    calc
      t * (k : ℝ) = (k : ℝ) * t := mul_comm _ _
      _ = (m : ℝ) * (2 * Real.pi) := hm.symm
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul,nsmul_eq_mul]
    rw [← mul_div_assoc,eq_div_iff hkR.ne'] at hm
    calc
      (m : ℝ) * (2 * Real.pi) = t * (k : ℝ) := hm.symm
      _ = (k : ℝ) * t := mul_comm _ _

/-- Least positive real return of the same normal unit ray in the literal
residual quotient. It is not an assertion about distances or lengths. -/
theorem actualNormalAngularFirstReturn (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {t : ℝ | 0 < t ∧ normalRayClass k t = normalRayClass k 0}
      (2*Real.pi/(k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hτ : 0 < 2*Real.pi/(k : ℝ) := div_pos Real.two_pi_pos hkR
  refine ⟨⟨hτ,(actualNormalAngularReturn_iff k hk _).mpr ⟨1,by simp⟩⟩,?_⟩
  intro t ht
  obtain ⟨m,hm⟩ := (actualNormalAngularReturn_iff k hk t).mp ht.2
  have ht0 : (0 : ℝ) < (m : ℝ)*(2*Real.pi/(k : ℝ)) := by
    rw [← hm]
    exact ht.1
  have hmR : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left ht0 hτ.le
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hmR
  have hmR₁ : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  rw [hm]
  exact le_mul_of_one_le_left hτ.le hmR₁

#print axioms normalAction_eq_native_fderiv
#print axioms normalRay_unit
#print axioms actualNormalRayClass_eq_zero_iff_torsion
#print axioms actualNormalAngularReturn_iff
#print axioms actualNormalAngularFirstReturn
end CannasHarness.Chapter24ActualTeardropAngularReturn
