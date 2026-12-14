import CannasHarness.Chapter25ActualBalancedLinkPhaseAction

/-! The exact topological quotient of the normalized balanced level is
the actual unit determinant-zero complex matrix link. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25Conifold

private theorem outer_of_det_zero (m : Mat) (h : determinant m = 0) :
    ∃ u v : Row, outer u v = m := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  have hdet : a*d = b*c := sub_eq_zero.mp h
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact ⟨(0,1),(c,d),by simp [outer]⟩
    · have hc : c = 0 := (mul_eq_zero.mp ((zero_mul d).symm.trans hdet).symm).resolve_left hb
      subst c
      have hd : (d/b)*b = d := div_mul_cancel₀ _ hb
      exact ⟨(1,d/b),(0,b),by simp [outer,hd]⟩
  · have hc : (c/a)*a = c := div_mul_cancel₀ _ ha
    have hd : (c/a)*b = d := by
      apply mul_right_cancel₀ ha
      calc
        (c/a)*b*a = ((c/a)*a)*b := by ring
        _ = c*b := by rw [hc]
        _ = d*a := by rw [mul_comm c b,← hdet,mul_comm]
    exact ⟨(1,c/a),(a,b),by simp [outer,hc,hd]⟩

private theorem normSq_nonzero_real_bridge (x : ℝ) : Complex.normSq (x : ℂ) = x^2 := by
  rw [Complex.normSq_ofReal,pow_two]

theorem pairToDetLink_surjective : Surjective pairToDetLink := by
  intro m
  obtain ⟨u,v,huv⟩ := outer_of_det_zero m.val m.property.1
  have hn : rowSquare u * rowSquare v = 1 := by
    rw [← outer_square,huv]
    exact m.property.2
  have hu : 0 < rowSquare u := lt_of_le_of_ne
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (fun hz => by
      rw [← hz,zero_mul] at hn
      exact zero_ne_one hn)
  let r : ℝ := Real.sqrt (rowSquare u)
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hr2 : r^2 = rowSquare u := Real.sq_sqrt hu.le
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have au : rowSquare (scaleRow (r : ℂ)⁻¹ u) = 1 := by
    rw [rowSquare_scaleRow,Complex.normSq_inv,normSq_nonzero_real_bridge,hr2,inv_mul_cancel₀ (ne_of_gt hu)]
  have av : rowSquare (scaleRow (r : ℂ) v) = 1 := by
    rw [rowSquare_scaleRow,normSq_nonzero_real_bridge,hr2,hn]
  refine ⟨(⟨_,au⟩,⟨_,av⟩),Subtype.ext ?_⟩
  change outer (scaleRow (r : ℂ)⁻¹ u) (scaleRow (r : ℂ) v) = m.val
  simpa only [inv_inv] using (outer_scale_inverse (r : ℂ)⁻¹ (inv_ne_zero hne) u v).trans huv

private def innerRow (a b : Row) : ℂ := a.1*conj b.1 + a.2*conj b.2

private theorem innerRow_self (a : UnitRow) : innerRow a.val a.val = 1 := by
  rw [innerRow,Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add]
  exact_mod_cast (show rowSquare a.val = 1 from a.property)

private theorem matrix_row_one_outer (u v w : Row) :
    innerRow (outer u v).1 w = u.1 * innerRow v w := by
  unfold innerRow outer
  ring

private theorem matrix_row_two_outer (u v w : Row) :
    innerRow (outer u v).2 w = u.2 * innerRow v w := by
  unfold innerRow outer
  ring

private theorem circle_of_normSq_one (z : ℂ) (h : Complex.normSq z = 1) : z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  rw [Metric.mem_sphere,dist_zero_right]
  rcases sq_eq_one_iff.mp h with he | he
  · exact he
  · linarith [norm_nonneg z]

private theorem equal_link_implies_phase (p q : UnitPair) (h : pairToDetLink p = pairToDetLink q) :
    ∃ z : Circle, z • p = q := by
  let z : ℂ := innerRow p.2.val q.2.val
  have ho : outer p.1.val p.2.val = outer q.1.val q.2.val := congrArg Subtype.val h
  have hp₁ : p.1.val.1 * z = q.1.val.1 := by
    rw [← matrix_row_one_outer p.1.val p.2.val q.2.val,ho,
      matrix_row_one_outer,innerRow_self,mul_one]
  have hp₂ : p.1.val.2 * z = q.1.val.2 := by
    rw [← matrix_row_two_outer p.1.val p.2.val q.2.val,ho,
      matrix_row_two_outer,innerRow_self,mul_one]
  have hp : scaleRow z p.1.val = q.1.val := by
    apply Prod.ext
    · exact (mul_comm _ _).trans hp₁
    · exact (mul_comm _ _).trans hp₂
  have hz : Complex.normSq z = 1 := by
    have hh := congrArg rowSquare hp
    rw [rowSquare_scaleRow,p.1.property,q.1.property,mul_one] at hh
    exact hh
  let w : Circle := ⟨z,circle_of_normSq_one z hz⟩
  have hnz : z ≠ 0 := Circle.coe_ne_zero w
  have cancel (x y y' : ℂ) (hx : x ≠ 0) (hxy : x*y = (x*z)*y') : z⁻¹*y = y' := by
    have hh : y = z*y' := mul_left_cancel₀ hx (hxy.trans (mul_assoc x z y'))
    rw [hh,← mul_assoc,inv_mul_cancel₀ hnz,one_mul]
  have hq : scaleRow z⁻¹ p.2.val = q.2.val := by
    by_cases hx : p.1.val.1 = 0
    · have hy : p.1.val.2 ≠ 0 := by
        intro hh
        have hunit : rowSquare p.1.val = 1 := p.1.property
        simp [rowSquare,hx,hh] at hunit
      apply Prod.ext
      · have ht := congrArg (fun a : Mat => a.2.1) ho
        exact cancel _ _ _ hy (by simpa only [outer,hp₂] using ht)
      · have ht := congrArg (fun a : Mat => a.2.2) ho
        exact cancel _ _ _ hy (by simpa only [outer,hp₂] using ht)
    · apply Prod.ext
      · have ht := congrArg (fun a : Mat => a.1.1) ho
        exact cancel _ _ _ hx (by simpa only [outer,hp₁] using ht)
      · have ht := congrArg (fun a : Mat => a.1.2) ho
        exact cancel _ _ _ hx (by simpa only [outer,hp₁] using ht)
  exact ⟨w,Prod.ext (Subtype.ext hp) (Subtype.ext hq)⟩

theorem pairToDetLink_fibers (p q : UnitPair) :
    pairToDetLink p = pairToDetLink q ↔ ∃ z : Circle, z • p = q := by
  refine ⟨equal_link_implies_phase p q,?_⟩
  rintro ⟨z,rfl⟩
  exact (pairToDetLink_invariant z p).symm

abbrev OppositePhaseLinkQuotient := Quotient (MulAction.orbitRel Circle UnitPair)

def phaseLinkDescend : OppositePhaseLinkQuotient → matrixLink :=
  Quotient.lift pairToDetLink (by
    intro p q h
    obtain ⟨z,rfl⟩ := MulAction.orbitRel_apply.mp h
    exact pairToDetLink_invariant z q)

theorem phaseLinkDescend_continuous : Continuous phaseLinkDescend :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr pairToDetLink_continuous

theorem phaseLinkDescend_bijective : Bijective phaseLinkDescend := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q h
    refine Quotient.sound (MulAction.orbitRel_apply.mpr ?_)
    obtain ⟨z,hz⟩ := (pairToDetLink_fibers q p).mp h.symm
    exact ⟨z,hz⟩
  · intro m
    obtain ⟨p,h⟩ := pairToDetLink_surjective m
    exact ⟨Quotient.mk (MulAction.orbitRel Circle UnitPair) p,h⟩

def actualOppositePhaseLinkHomeomorph : OppositePhaseLinkQuotient ≃ₜ matrixLink :=
  (Equiv.ofBijective phaseLinkDescend phaseLinkDescend_bijective).toHomeomorphOfContinuousClosed
    phaseLinkDescend_continuous phaseLinkDescend_continuous.isClosedMap

theorem actualOppositePhaseLinkHomeomorph_mk (p : UnitPair) :
    actualOppositePhaseLinkHomeomorph (Quotient.mk (MulAction.orbitRel Circle UnitPair) p) = pairToDetLink p := rfl

#print axioms pairToDetLink_surjective
#print axioms pairToDetLink_fibers
#print axioms phaseLinkDescend_continuous
#print axioms phaseLinkDescend_bijective
#print axioms actualOppositePhaseLinkHomeomorph
#print axioms actualOppositePhaseLinkHomeomorph_mk
end CannasHarness.Smooth.Ch25Conifold
